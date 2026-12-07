module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu-Han Huang, Venugopal V. Veeravalli,
   "Finite-Horizon Quickest Change Detection Balancing Latency with False Alarm Probability",
   arXiv:2511.12803 (v1), https://arxiv.org/abs/2511.12803. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Statistics.Sequential.ConfidenceSequence
public import PaperLib.Statistics.Sequential.WaldIdentity
public import Mathlib.Probability.Moments.SubGaussian

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.NumberTheory.ZetaValues

/-!
# Generalized Likelihood Ratio Split Identities and Sub-Gaussian Concentration Bounds

This module formalizes, under standard Lean axioms, the Gaussian likelihood-ratio split identities,
mixture supermartingale concentration inequalities, and two-sample sub-Gaussian tail bounds used in
the unknown pre- and post-change distribution analysis of `arXiv:2511.12803v1`:

1. **Gaussian density, Gaussian KL divergence, empirical means, and change gap**:
   `gaussianDensity`, `gaussianKL`, `empiricalMean`, and `changeGap`, together with sum-recovery
   and interval-partition laws.
2. **Generalized likelihood ratio split identity and variational two-sample decompositions**:
   sum-of-squares decomposition around the empirical mean, closed-form maximization of Gaussian
   product likelihoods over unknown mean parameters, the logarithmic generalized likelihood ratio
   split identity (`log_glr_split_eq_gaussianKL`), the variational infimum representation
   (`glrSplitStat_eq_iInf_add_gaussianKL`, `glrSplitStat_le_add_gaussianKL`), and the two-sample
   squared-difference formula (`glrSplitStat_eq_twoSample_sq`).
3. **Kaufmann–Koolen mixture supermartingale and time-uniform concentration**:
   the constant bound `kaufmannKoolenConst ≤ 11 / 2`, the explicit geometric-grid mixture
   supermartingale `kaufmannKoolenMixtureProcess` and its level-set inclusion
   (`exists_mixture_supermartingale_inclusion`), the time-uniform concentration inequality
   (`measureReal_exists_mixProcess_gt_le`), and its shifted-index corollary
   (`measureReal_exists_shifted_mixProcess_gt_le`).
4. **Two-sample sub-Gaussian empirical-mean difference concentration**:
   both non-strict (`measureReal_twoSample_subGaussian_diff_ge_le`) and strict
   (`measureReal_twoSample_subGaussian_diff_gt_le`) two-sided exponential tail bounds for the
   scaled squared difference of independent sub-Gaussian empirical means.

## Main declarations

- `Papers.«arxiv-2511.12803».gaussianDensity`,
  `Papers.«arxiv-2511.12803».gaussianKL`,
  `Papers.«arxiv-2511.12803».empiricalMean`,
  `Papers.«arxiv-2511.12803».changeGap`,
  `Papers.«arxiv-2511.12803».glrSplitStat`.
- `Papers.«arxiv-2511.12803».sum_Icc_sq_sub_eq`,
  `Papers.«arxiv-2511.12803».iInf_sum_Icc_sq_sub`,
  `Papers.«arxiv-2511.12803».iSup_prod_Icc_gaussianDensity`,
  `Papers.«arxiv-2511.12803».log_glr_split_eq_gaussianKL`,
  `Papers.«arxiv-2511.12803».glr_split_ratio_eq_exp_glrSplitStat`,
  `Papers.«arxiv-2511.12803».glrSplitStat_le_add_gaussianKL`,
  `Papers.«arxiv-2511.12803».glrSplitStat_eq_iInf_add_gaussianKL`,
  `Papers.«arxiv-2511.12803».glrSplitStat_eq_twoSample_sq`.
- `Papers.«arxiv-2511.12803».kaufmannKoolenConst`,
  `Papers.«arxiv-2511.12803».kaufmannKoolenConst_le`,
  `Papers.«arxiv-2511.12803».mixProcess`,
  `Papers.«arxiv-2511.12803».kaufmannKoolenMixtureProcess`,
  `Papers.«arxiv-2511.12803».isTestSupermartingale_kaufmannKoolenMixtureProcess`,
  `Papers.«arxiv-2511.12803».exists_mixture_supermartingale_inclusion`,
  `Papers.«arxiv-2511.12803».measureReal_exists_mixProcess_gt_le`,
  `Papers.«arxiv-2511.12803».measureReal_exists_shifted_mixProcess_gt_le`.
- `Papers.«arxiv-2511.12803».measureReal_twoSample_subGaussian_diff_ge_le`,
  `Papers.«arxiv-2511.12803».measureReal_twoSample_subGaussian_diff_gt_le`.

## Source correspondence

From `main.tex`:

- Section 4.2 (`\label{sec:pre-post-unknown}`, lines 364, 372–386): `changeGap`, `gaussianDensity`,
  `gaussianKL`, `empiricalMean`, `glrSplitStat`.
- Lemma 1 (`\label{lem:GLR-kl-unknown-pre-post}`, `\label{eq:lr-kl}`, line 378) and Appendix C
  (`\label{sec:lem1}`, `\label{eq:lem1_proof}`, lines 841–860): `sum_Icc_sq_sub_eq`,
  `iInf_sum_Icc_sq_sub`, `iSup_prod_Icc_gaussianDensity`, `log_glr_split_eq_gaussianKL`,
  `glr_split_ratio_eq_exp_glrSplitStat`.
- Appendix D (`\label{sec:thm3}`, lines 978, 998, 1020–1022): `glrSplitStat_self`,
  `add_gaussianKL_eq_glrSplitStat_add`, `glrSplitStat_le_add_gaussianKL`,
  `glrSplitStat_eq_iInf_add_gaussianKL`, `glrSplitStat_eq_twoSample_sq`.
- Appendix D, Lemma 4 (`\label{lem:mix_martin}`, `\label{eq:mix_mart}`, line 897) and
  Kaufmann–Koolen Lemma 13 (`\label{eq:mix_martin_include-1}`, lines 909–916):
  `kaufmannKoolenConst`, `kaufmannKoolenConst_le`, `mixProcess`, `kaufmannKoolenMixtureProcess`,
  `isTestSupermartingale_kaufmannKoolenMixtureProcess`,
  `exists_mixture_supermartingale_inclusion`, `measureReal_exists_mixProcess_gt_le`,
  `measureReal_exists_shifted_mixProcess_gt_le`.
- Appendix D, Lemma 6 (`\label{lem:sub_Gaussian_diff}`, line 1002):
  `measureReal_twoSample_subGaussian_diff_ge_le`, `measureReal_twoSample_subGaussian_diff_gt_le`.
-/

@[expose] public section

open Filter Function Set Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2511_12803

/-! ### Gaussian density, Gaussian KL divergence, empirical mean, and change gap -/

/-- Univariate Gaussian probability density with standard deviation parameter `σ` (variance `σ ^ 2`)
and mean `μ`, evaluated at `x : ℝ`. -/
noncomputable def gaussianDensity (σ μ x : ℝ) : ℝ :=
  (1 / Real.sqrt (2 * Real.pi * σ ^ 2)) * Real.exp (-((x - μ) ^ 2) / (2 * σ ^ 2))

/-- Definitional formula for `gaussianDensity`. -/
lemma gaussianDensity_def (σ μ x : ℝ) :
    gaussianDensity σ μ x =
      (1 / Real.sqrt (2 * Real.pi * σ ^ 2)) * Real.exp (-((x - μ) ^ 2) / (2 * σ ^ 2)) :=
  rfl

/-- For `0 < σ`, `gaussianDensity σ μ x` is strictly positive everywhere. -/
lemma gaussianDensity_pos {σ : ℝ} (hσ : 0 < σ) (μ x : ℝ) :
    0 < gaussianDensity σ μ x := by
  rw [gaussianDensity_def]
  have hpi : 0 < 2 * Real.pi * σ ^ 2 := by positivity
  exact mul_pos (one_div_pos.mpr (Real.sqrt_pos.mpr hpi)) (Real.exp_pos _)

/-- `gaussianDensity σ μ x` is nonnegative for all `σ μ x : ℝ`. -/
lemma gaussianDensity_nonneg (σ μ x : ℝ) :
    0 ≤ gaussianDensity σ μ x := by
  rw [gaussianDensity_def]
  exact mul_nonneg (one_div_nonneg.mpr (Real.sqrt_nonneg _)) (Real.exp_nonneg _)

/-- Kullback–Leibler divergence `(x - y) ^ 2 / (2 * σ ^ 2)` between two univariate Gaussian
distributions with common variance `σ ^ 2` and means `x` and `y`. -/
noncomputable def gaussianKL (σ x y : ℝ) : ℝ :=
  (x - y) ^ 2 / (2 * σ ^ 2)

/-- Definitional formula for `gaussianKL`. -/
lemma gaussianKL_def (σ x y : ℝ) :
    gaussianKL σ x y = (x - y) ^ 2 / (2 * σ ^ 2) :=
  rfl

/-- `gaussianKL` vanishes when the two mean arguments coincide. -/
@[simp, grind =]
lemma gaussianKL_self (σ x : ℝ) :
    gaussianKL σ x x = 0 := by
  simp [gaussianKL]

/-- `gaussianKL` is nonnegative for all `σ x y : ℝ`. -/
lemma gaussianKL_nonneg (σ x y : ℝ) :
    0 ≤ gaussianKL σ x y := by
  rw [gaussianKL_def]
  positivity

/-- Symmetry of `gaussianKL` in its two mean arguments. -/
lemma gaussianKL_comm (σ x y : ℝ) :
    gaussianKL σ x y = gaussianKL σ y x := by
  simp only [gaussianKL]
  ring

/-- The empirical mean `(∑ i ∈ Finset.Icc m n, X i ω) / (n + 1 - m)` of observations
`X m ω, …, X n ω`. -/
noncomputable def empiricalMean {Ω : Type*} (X : ℕ → Ω → ℝ) (m n : ℕ) (ω : Ω) : ℝ :=
  (∑ i ∈ Finset.Icc m n, X i ω) / ((n + 1 - m : ℕ) : ℝ)

/-- Definitional formula for `empiricalMean`. -/
lemma empiricalMean_def {Ω : Type*} (X : ℕ → Ω → ℝ) (m n : ℕ) (ω : Ω) :
    empiricalMean X m n ω = (∑ i ∈ Finset.Icc m n, X i ω) / ((n + 1 - m : ℕ) : ℝ) :=
  rfl

/-- Over a singleton window `[n, n]`, `empiricalMean X n n ω` equals `X n ω`. -/
@[simp, grind =]
lemma empiricalMean_self {Ω : Type*} (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    empiricalMean X n n ω = X n ω := by
  simp [empiricalMean]

/-- When `n < m`, `empiricalMean X m n ω` vanishes. -/
lemma empiricalMean_of_lt {Ω : Type*} (X : ℕ → Ω → ℝ) {m n : ℕ} (h : n < m) (ω : Ω) :
    empiricalMean X m n ω = 0 := by
  have hempty : Finset.Icc m n = ∅ := Finset.Icc_eq_empty_of_lt h
  simp [empiricalMean, hempty]

/-- Multiplying `empiricalMean X m n ω` by the window length `((n + 1 - m : ℕ) : ℝ)` recovers the
window sum `∑ i ∈ Finset.Icc m n, X i ω` for all `m n : ℕ`. -/
@[simp, grind =]
lemma mul_empiricalMean_eq_sum_all {Ω : Type*} (X : ℕ → Ω → ℝ) (m n : ℕ) (ω : Ω) :
    ((n + 1 - m : ℕ) : ℝ) * empiricalMean X m n ω = ∑ i ∈ Finset.Icc m n, X i ω := by
  by_cases hmn : m ≤ n
  · have hpos : (0 : ℝ) < ((n + 1 - m : ℕ) : ℝ) := by
      exact_mod_cast Nat.sub_pos_of_lt (Nat.lt_succ_of_le hmn)
    rw [empiricalMean_def, mul_div_cancel₀ _ hpos.ne']
  · have hlt : n < m := not_le.mp hmn
    have hsub : n + 1 - m = 0 := Nat.sub_eq_zero_of_le hlt
    have hempty : Finset.Icc m n = ∅ := Finset.Icc_eq_empty_of_lt hlt
    simp [hsub, hempty]

/-- Multiplying `empiricalMean X m n ω` by `((n + 1 - m : ℕ) : ℝ)` recovers the window sum when
`m ≤ n`. -/
lemma mul_empiricalMean_eq_sum {Ω : Type*} (X : ℕ → Ω → ℝ) {m n : ℕ} (_hmn : m ≤ n) (ω : Ω) :
    ((n + 1 - m : ℕ) : ℝ) * empiricalMean X m n ω = ∑ i ∈ Finset.Icc m n, X i ω :=
  mul_empiricalMean_eq_sum_all X m n ω

/-- For `1 ≤ k`, `(k : ℝ) * empiricalMean X 1 k ω` equals `∑ i ∈ Finset.Icc 1 k, X i ω`. -/
lemma mul_empiricalMean_one_eq_sum {Ω : Type*} (X : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) :
    (k : ℝ) * empiricalMean X 1 k ω = ∑ i ∈ Finset.Icc 1 k, X i ω := by
  simpa using mul_empiricalMean_eq_sum_all X 1 k ω

/-- For `k ≤ n`, `((n - k : ℕ) : ℝ) * empiricalMean X (k + 1) n ω` equals
`∑ i ∈ Finset.Icc (k + 1) n, X i ω`. -/
lemma mul_empiricalMean_succ_eq_sum {Ω : Type*} (X : ℕ → Ω → ℝ) (k n : ℕ) (ω : Ω) :
    ((n - k : ℕ) : ℝ) * empiricalMean X (k + 1) n ω = ∑ i ∈ Finset.Icc (k + 1) n, X i ω := by
  simpa [Nat.succ_sub_succ] using mul_empiricalMean_eq_sum_all X (k + 1) n ω

/-- Partition of a window sum over `Finset.Icc 1 n` at split point `k` (`1 ≤ k ≤ n`). -/
lemma sum_Icc_one_split {M : Type*} [AddCommMonoid M] (f : ℕ → M) {k n : ℕ}
    (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    ∑ i ∈ Finset.Icc 1 n, f i =
      (∑ i ∈ Finset.Icc 1 k, f i) + ∑ i ∈ Finset.Icc (k + 1) n, f i := by
  have hunion : Finset.Icc 1 n = Finset.Icc 1 k ∪ Finset.Icc (k + 1) n := by
    ext i
    simp only [Finset.mem_Icc, Finset.mem_union]
    omega
  have hdisj : Disjoint (Finset.Icc 1 k) (Finset.Icc (k + 1) n) := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    simp only [Finset.mem_Icc] at hi1 hi2
    omega
  rw [hunion, Finset.sum_union hdisj]

/-- Weighted-mean decomposition `(n : ℝ) * empiricalMean X 1 n ω = (k : ℝ) * empiricalMean X 1 k ω +
((n - k : ℕ) : ℝ) * empiricalMean X (k + 1) n ω` for `1 ≤ k ≤ n`. -/
lemma mul_empiricalMean_one_split {Ω : Type*} (X : ℕ → Ω → ℝ) {k n : ℕ}
    (hk1 : 1 ≤ k) (hkn : k ≤ n) (ω : Ω) :
    (n : ℝ) * empiricalMean X 1 n ω =
      (k : ℝ) * empiricalMean X 1 k ω + ((n - k : ℕ) : ℝ) * empiricalMean X (k + 1) n ω := by
  rw [mul_empiricalMean_one_eq_sum, mul_empiricalMean_one_eq_sum, mul_empiricalMean_succ_eq_sum,
    sum_Icc_one_split (fun i ↦ X i ω) hk1 hkn]

/-- The change gap `Δ = |μ₀ - μ₁|` between pre- and post-change means `μ₀` and `μ₁`. -/
def changeGap (μ₀ μ₁ : ℝ) : ℝ :=
  |μ₀ - μ₁|

/-- Definitional formula for `changeGap`. -/
lemma changeGap_def (μ₀ μ₁ : ℝ) :
    changeGap μ₀ μ₁ = |μ₀ - μ₁| :=
  rfl

/-- `changeGap μ₀ μ₁` is nonnegative. -/
lemma changeGap_nonneg (μ₀ μ₁ : ℝ) :
    0 ≤ changeGap μ₀ μ₁ :=
  abs_nonneg _

/-- Symmetry of `changeGap`. -/
lemma changeGap_comm (μ₀ μ₁ : ℝ) :
    changeGap μ₀ μ₁ = changeGap μ₁ μ₀ :=
  abs_sub_comm μ₀ μ₁

/-- The square of `changeGap μ₀ μ₁` equals `(μ₀ - μ₁) ^ 2`. -/
@[simp, grind =]
lemma changeGap_sq (μ₀ μ₁ : ℝ) :
    changeGap μ₀ μ₁ ^ 2 = (μ₀ - μ₁) ^ 2 :=
  sq_abs (μ₀ - μ₁)

/-! ### Generalized likelihood ratio split identity and algebraic decompositions -/

/-- Sum-of-squares decomposition around the empirical mean over `Finset.Icc m n`:
`∑ i ∈ Icc m n, (X i ω - μ') ^ 2 =
  ∑ i ∈ Icc m n, (X i ω - μ̂) ^ 2 + (n + 1 - m) * (μ̂ - μ') ^ 2`. -/
theorem sum_Icc_sq_sub_eq {Ω : Type*} (X : ℕ → Ω → ℝ) (m n : ℕ) (μ' : ℝ) (ω : Ω) :
    ∑ i ∈ Finset.Icc m n, (X i ω - μ') ^ 2 =
      (∑ i ∈ Finset.Icc m n, (X i ω - empiricalMean X m n ω) ^ 2) +
        ((n + 1 - m : ℕ) : ℝ) * (empiricalMean X m n ω - μ') ^ 2 := by
  set μhat := empiricalMean X m n ω
  have hterm : ∀ i : ℕ, (X i ω - μ') ^ 2 =
      (X i ω - μhat) ^ 2 + 2 * (μhat - μ') * X i ω + ((μhat - μ') ^ 2 - 2 * (μhat - μ') * μhat) :=
    fun i ↦ by ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Nat.card_Icc,
    nsmul_eq_mul]
  have hsum : ∑ i ∈ Finset.Icc m n, X i ω = ((n + 1 - m : ℕ) : ℝ) * μhat :=
    (mul_empiricalMean_eq_sum_all X m n ω).symm
  rw [hsum]
  ring

/-- The empirical mean `empiricalMean X m n ω` minimizes `μ' ↦ ∑ i ∈ Finset.Icc m n, (X i ω - μ')^2`
over `ℝ`. -/
theorem iInf_sum_Icc_sq_sub {Ω : Type*} (X : ℕ → Ω → ℝ) (m n : ℕ) (ω : Ω) :
    (⨅ μ' : ℝ, ∑ i ∈ Finset.Icc m n, (X i ω - μ') ^ 2) =
      ∑ i ∈ Finset.Icc m n, (X i ω - empiricalMean X m n ω) ^ 2 := by
  refine le_antisymm ?_ ?_
  · refine ciInf_le ⟨0, ?_⟩ (empiricalMean X m n ω)
    rintro _ ⟨μ', rfl⟩
    exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  · refine le_ciInf fun μ' ↦ ?_
    rw [sum_Icc_sq_sub_eq X m n μ' ω]
    have hnn : 0 ≤ ((n + 1 - m : ℕ) : ℝ) * (empiricalMean X m n ω - μ') ^ 2 := by positivity
    linarith

/-- Product of univariate Gaussian densities over `Finset.Icc m n` expressed via the sum of squared
deviations. -/
theorem prod_Icc_gaussianDensity {Ω : Type*} (σ : ℝ) (X : ℕ → Ω → ℝ) (m n : ℕ) (μ' : ℝ) (ω : Ω) :
    ∏ i ∈ Finset.Icc m n, gaussianDensity σ μ' (X i ω) =
      (1 / Real.sqrt (2 * Real.pi * σ ^ 2)) ^ (n + 1 - m) *
        Real.exp (-(∑ i ∈ Finset.Icc m n, (X i ω - μ') ^ 2) / (2 * σ ^ 2)) := by
  simp_rw [gaussianDensity_def, Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Icc,
    ← Real.exp_sum]
  congr 2
  rw [← Finset.sum_div, Finset.sum_neg_distrib]

/-- Closed-form supremum of the Gaussian product likelihood over `μ' : ℝ` on `Finset.Icc m n`. -/
theorem iSup_prod_Icc_gaussianDensity {Ω : Type*} {σ : ℝ} (hσ : 0 < σ) (X : ℕ → Ω → ℝ)
    (m n : ℕ) (ω : Ω) :
    (⨆ μ' : ℝ, ∏ i ∈ Finset.Icc m n, gaussianDensity σ μ' (X i ω)) =
      (1 / Real.sqrt (2 * Real.pi * σ ^ 2)) ^ (n + 1 - m) *
        Real.exp (-(∑ i ∈ Finset.Icc m n, (X i ω - empiricalMean X m n ω) ^ 2) / (2 * σ ^ 2)) := by
  have hle : ∀ μ' : ℝ, ∏ i ∈ Finset.Icc m n, gaussianDensity σ μ' (X i ω) ≤
      (1 / Real.sqrt (2 * Real.pi * σ ^ 2)) ^ (n + 1 - m) *
        Real.exp (-(∑ i ∈ Finset.Icc m n, (X i ω - empiricalMean X m n ω) ^ 2) / (2 * σ ^ 2)) := by
    intro μ'
    rw [prod_Icc_gaussianDensity]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) ?_
    · rw [sum_Icc_sq_sub_eq X m n μ' ω]
      have hnn : 0 ≤ ((n + 1 - m : ℕ) : ℝ) * (empiricalMean X m n ω - μ') ^ 2 := by positivity
      have h2σ : 0 < 2 * σ ^ 2 := by positivity
      exact div_le_div_of_nonneg_right (by linarith) h2σ.le
    · positivity
  refine le_antisymm (ciSup_le hle) ?_
  have h_att : ∏ i ∈ Finset.Icc m n, gaussianDensity σ (empiricalMean X m n ω) (X i ω) =
      (1 / Real.sqrt (2 * Real.pi * σ ^ 2)) ^ (n + 1 - m) *
        Real.exp (-(∑ i ∈ Finset.Icc m n, (X i ω - empiricalMean X m n ω) ^ 2) / (2 * σ ^ 2)) :=
    prod_Icc_gaussianDensity σ X m n (empiricalMean X m n ω) ω
  rw [← h_att]
  exact le_ciSup ⟨_, forall_mem_range.mpr hle⟩ (empiricalMean X m n ω)

/-- For `0 < σ`, the supremum of the Gaussian product likelihood over `μ' : ℝ` is strictly
positive. -/
theorem iSup_prod_Icc_gaussianDensity_pos {Ω : Type*} {σ : ℝ} (hσ : 0 < σ) (X : ℕ → Ω → ℝ)
    (m n : ℕ) (ω : Ω) :
    0 < ⨆ μ' : ℝ, ∏ i ∈ Finset.Icc m n, gaussianDensity σ μ' (X i ω) := by
  rw [iSup_prod_Icc_gaussianDensity hσ]
  have hpi : 0 < 2 * Real.pi * σ ^ 2 := by positivity
  exact mul_pos (pow_pos (one_div_pos.mpr (Real.sqrt_pos.mpr hpi)) _) (Real.exp_pos _)

/-- The split Kullback–Leibler statistic
`k * D(μ̂_{1:k}; μ̂_{1:n}) + (n - k) * D(μ̂_{k+1:n}; μ̂_{1:n})` at split index `k` and
horizon `n`. -/
noncomputable def glrSplitStat {Ω : Type*} (σ : ℝ) (X : ℕ → Ω → ℝ) (k n : ℕ) (ω : Ω) : ℝ :=
  (k : ℝ) * gaussianKL σ (empiricalMean X 1 k ω) (empiricalMean X 1 n ω) +
    ((n - k : ℕ) : ℝ) * gaussianKL σ (empiricalMean X (k + 1) n ω) (empiricalMean X 1 n ω)

/-- Definitional formula for `glrSplitStat`. -/
lemma glrSplitStat_def {Ω : Type*} (σ : ℝ) (X : ℕ → Ω → ℝ) (k n : ℕ) (ω : Ω) :
    glrSplitStat σ X k n ω =
      (k : ℝ) * gaussianKL σ (empiricalMean X 1 k ω) (empiricalMean X 1 n ω) +
        ((n - k : ℕ) : ℝ) * gaussianKL σ (empiricalMean X (k + 1) n ω) (empiricalMean X 1 n ω) :=
  rfl

/-- `glrSplitStat σ X k n ω` is nonnegative for all `σ k n ω`. -/
lemma glrSplitStat_nonneg {Ω : Type*} (σ : ℝ) (X : ℕ → Ω → ℝ) (k n : ℕ) (ω : Ω) :
    0 ≤ glrSplitStat σ X k n ω :=
  add_nonneg (mul_nonneg (Nat.cast_nonneg k) (gaussianKL_nonneg _ _ _))
    (mul_nonneg (Nat.cast_nonneg _) (gaussianKL_nonneg _ _ _))

/-- At the boundary split `k = n`, `glrSplitStat σ X n n ω` vanishes. -/
@[simp, grind =]
lemma glrSplitStat_self {Ω : Type*} (σ : ℝ) (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    glrSplitStat σ X n n ω = 0 := by
  simp [glrSplitStat]

/-- Two-group analysis-of-variance decomposition of the total centered sum of squares over `[1, n]`
into within-group sums of squares on `[1, k]` and `[k + 1, n]` plus `2 * σ ^ 2 * glrSplitStat`. -/
theorem sum_Icc_one_sq_sub_split {Ω : Type*} (X : ℕ → Ω → ℝ) {k n : ℕ}
    (hk1 : 1 ≤ k) (hkn : k ≤ n) (ω : Ω) :
    ∑ i ∈ Finset.Icc 1 n, (X i ω - empiricalMean X 1 n ω) ^ 2 =
      (∑ i ∈ Finset.Icc 1 k, (X i ω - empiricalMean X 1 k ω) ^ 2) +
        (∑ i ∈ Finset.Icc (k + 1) n, (X i ω - empiricalMean X (k + 1) n ω) ^ 2) +
        ((k : ℝ) * (empiricalMean X 1 k ω - empiricalMean X 1 n ω) ^ 2 +
          ((n - k : ℕ) : ℝ) * (empiricalMean X (k + 1) n ω - empiricalMean X 1 n ω) ^ 2) := by
  rw [sum_Icc_one_split (fun i ↦ (X i ω - empiricalMean X 1 n ω) ^ 2) hk1 hkn,
    sum_Icc_sq_sub_eq X 1 k (empiricalMean X 1 n ω) ω,
    sum_Icc_sq_sub_eq X (k + 1) n (empiricalMean X 1 n ω) ω]
  simp only [Nat.succ_sub_succ, Nat.sub_zero]
  ring

/-- **Exponential generalized likelihood ratio split identity**: for `0 < σ` and `1 ≤ k ≤ n`, the
ratio of the split-sample profile Gaussian likelihood to the full-sample profile Gaussian likelihood
equals `Real.exp (glrSplitStat σ X k n ω)`. -/
theorem glr_split_ratio_eq_exp_glrSplitStat {Ω : Type*} {σ : ℝ} (hσ : 0 < σ) (X : ℕ → Ω → ℝ)
    {k n : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) (ω : Ω) :
    ((⨆ μ₀' : ℝ, ∏ i ∈ Finset.Icc 1 k, gaussianDensity σ μ₀' (X i ω)) *
      (⨆ μ₁' : ℝ, ∏ i ∈ Finset.Icc (k + 1) n, gaussianDensity σ μ₁' (X i ω))) /
      (⨆ μ : ℝ, ∏ i ∈ Finset.Icc 1 n, gaussianDensity σ μ (X i ω)) =
      Real.exp (glrSplitStat σ X k n ω) := by
  rw [iSup_prod_Icc_gaussianDensity hσ X 1 k ω, iSup_prod_Icc_gaussianDensity hσ X (k + 1) n ω,
    iSup_prod_Icc_gaussianDensity hσ X 1 n ω]
  simp only [Nat.succ_sub_succ, Nat.sub_zero]
  set c : ℝ := 1 / Real.sqrt (2 * Real.pi * σ ^ 2)
  set E₁ : ℝ := Real.exp (-(∑ i ∈ Finset.Icc 1 k, (X i ω - empiricalMean X 1 k ω) ^ 2) /
    (2 * σ ^ 2))
  set E₂ : ℝ := Real.exp (-(∑ i ∈ Finset.Icc (k + 1) n,
    (X i ω - empiricalMean X (k + 1) n ω) ^ 2) / (2 * σ ^ 2))
  have hc_pos : 0 < c := by
    have hpi : 0 < 2 * Real.pi * σ ^ 2 := by positivity
    exact one_div_pos.mpr (Real.sqrt_pos.mpr hpi)
  have hpow : c ^ k * c ^ (n - k) = c ^ n := by
    rw [← pow_add, Nat.add_sub_of_le hkn]
  have hmul : (c ^ k * E₁) * (c ^ (n - k) * E₂) = c ^ n * (E₁ * E₂) := by
    calc (c ^ k * E₁) * (c ^ (n - k) * E₂)
        = (c ^ k * c ^ (n - k)) * (E₁ * E₂) := by ring
      _ = c ^ n * (E₁ * E₂) := by rw [hpow]
  rw [hmul, mul_div_mul_left _ _ (pow_ne_zero n hc_pos.ne')]
  dsimp only [E₁, E₂]
  rw [← Real.exp_add, ← Real.exp_sub]
  congr 1
  rw [sum_Icc_one_sq_sub_split X hk1 hkn ω, glrSplitStat_def, gaussianKL_def, gaussianKL_def]
  ring

/-- **Generalized likelihood ratio split identity**: for `0 < σ` and `1 ≤ k ≤ n`, the logarithm of
the generalized likelihood ratio split at `k` equals
`k * D(μ̂_{1:k}; μ̂_{1:n}) + (n - k) * D(μ̂_{k+1:n}; μ̂_{1:n})`. -/
theorem log_glr_split_eq_gaussianKL {Ω : Type*} {σ : ℝ} (hσ : 0 < σ) (X : ℕ → Ω → ℝ)
    {k n : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) (ω : Ω) :
    Real.log
      (((⨆ μ₀' : ℝ, ∏ i ∈ Finset.Icc 1 k, gaussianDensity σ μ₀' (X i ω)) *
        (⨆ μ₁' : ℝ, ∏ i ∈ Finset.Icc (k + 1) n, gaussianDensity σ μ₁' (X i ω))) /
        (⨆ μ : ℝ, ∏ i ∈ Finset.Icc 1 n, gaussianDensity σ μ (X i ω))) =
      glrSplitStat σ X k n ω := by
  rw [glr_split_ratio_eq_exp_glrSplitStat hσ X hk1 hkn ω, Real.log_exp]

/-- Exact quadratic decomposition of `k * D(μ̂_{1:k}; μ) + (n - k) * D(μ̂_{k+1:n}; μ)` around
`μ = empiricalMean X 1 n ω` for `1 ≤ k ≤ n`. -/
theorem add_gaussianKL_eq_glrSplitStat_add {Ω : Type*} (σ : ℝ) (X : ℕ → Ω → ℝ)
    {k n : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) (μ : ℝ) (ω : Ω) :
    (k : ℝ) * gaussianKL σ (empiricalMean X 1 k ω) μ +
      ((n - k : ℕ) : ℝ) * gaussianKL σ (empiricalMean X (k + 1) n ω) μ =
      glrSplitStat σ X k n ω + (n : ℝ) * gaussianKL σ (empiricalMean X 1 n ω) μ := by
  have hmean := mul_empiricalMean_one_split X hk1 hkn ω
  have hnat : (n : ℝ) = (k : ℝ) + ((n - k : ℕ) : ℝ) := by
    exact_mod_cast (Nat.add_sub_of_le hkn).symm
  simp only [glrSplitStat_def, gaussianKL_def]
  have hnum : (k : ℝ) * (empiricalMean X 1 k ω - μ) ^ 2 +
      ((n - k : ℕ) : ℝ) * (empiricalMean X (k + 1) n ω - μ) ^ 2 =
      (k : ℝ) * (empiricalMean X 1 k ω - empiricalMean X 1 n ω) ^ 2 +
        ((n - k : ℕ) : ℝ) * (empiricalMean X (k + 1) n ω - empiricalMean X 1 n ω) ^ 2 +
        (n : ℝ) * (empiricalMean X 1 n ω - μ) ^ 2 := by
    linear_combination -2 * (empiricalMean X 1 n ω - μ) * hmean -
      (μ ^ 2 - (empiricalMean X 1 n ω) ^ 2) * hnat
  calc (k : ℝ) * ((empiricalMean X 1 k ω - μ) ^ 2 / (2 * σ ^ 2)) +
        ((n - k : ℕ) : ℝ) * ((empiricalMean X (k + 1) n ω - μ) ^ 2 / (2 * σ ^ 2))
      = ((k : ℝ) * (empiricalMean X 1 k ω - μ) ^ 2 +
          ((n - k : ℕ) : ℝ) * (empiricalMean X (k + 1) n ω - μ) ^ 2) / (2 * σ ^ 2) := by ring
    _ = ((k : ℝ) * (empiricalMean X 1 k ω - empiricalMean X 1 n ω) ^ 2 +
          ((n - k : ℕ) : ℝ) * (empiricalMean X (k + 1) n ω - empiricalMean X 1 n ω) ^ 2 +
          (n : ℝ) * (empiricalMean X 1 n ω - μ) ^ 2) / (2 * σ ^ 2) := by rw [hnum]
    _ = (k : ℝ) * ((empiricalMean X 1 k ω - empiricalMean X 1 n ω) ^ 2 / (2 * σ ^ 2)) +
          ((n - k : ℕ) : ℝ) *
            ((empiricalMean X (k + 1) n ω - empiricalMean X 1 n ω) ^ 2 / (2 * σ ^ 2)) +
          (n : ℝ) * ((empiricalMean X 1 n ω - μ) ^ 2 / (2 * σ ^ 2)) := by ring

/-- For any reference mean `μ : ℝ` and `1 ≤ k ≤ n`, `glrSplitStat σ X k n ω` is bounded above by
`k * D(μ̂_{1:k}; μ) + (n - k) * D(μ̂_{k+1:n}; μ)`. -/
theorem glrSplitStat_le_add_gaussianKL {Ω : Type*} (σ : ℝ) (X : ℕ → Ω → ℝ)
    {k n : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) (μ : ℝ) (ω : Ω) :
    glrSplitStat σ X k n ω ≤
      (k : ℝ) * gaussianKL σ (empiricalMean X 1 k ω) μ +
        ((n - k : ℕ) : ℝ) * gaussianKL σ (empiricalMean X (k + 1) n ω) μ := by
  rw [add_gaussianKL_eq_glrSplitStat_add σ X hk1 hkn μ ω]
  have hnn : 0 ≤ (n : ℝ) * gaussianKL σ (empiricalMean X 1 n ω) μ :=
    mul_nonneg (Nat.cast_nonneg n) (gaussianKL_nonneg _ _ _)
  linarith

/-- Variational representation of `glrSplitStat σ X k n ω` as the infimum over `μ : ℝ` of
`k * D(μ̂_{1:k}; μ) + (n - k) * D(μ̂_{k+1:n}; μ)`. -/
theorem glrSplitStat_eq_iInf_add_gaussianKL {Ω : Type*} (σ : ℝ) (X : ℕ → Ω → ℝ)
    {k n : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) (ω : Ω) :
    glrSplitStat σ X k n ω =
      ⨅ μ : ℝ, ((k : ℝ) * gaussianKL σ (empiricalMean X 1 k ω) μ +
        ((n - k : ℕ) : ℝ) * gaussianKL σ (empiricalMean X (k + 1) n ω) μ) := by
  refine le_antisymm (le_ciInf fun μ ↦ glrSplitStat_le_add_gaussianKL σ X hk1 hkn μ ω) ?_
  exact ciInf_le ⟨0, by
    rintro _ ⟨μ, rfl⟩
    exact add_nonneg (mul_nonneg (Nat.cast_nonneg k) (gaussianKL_nonneg _ _ _))
      (mul_nonneg (Nat.cast_nonneg _) (gaussianKL_nonneg _ _ _))⟩ (empiricalMean X 1 n ω)

/-- Two-sample squared-difference formula for `glrSplitStat`: for `1 ≤ k < n`,
`glrSplitStat σ X k n ω = (k * (n - k) / (2 * σ ^ 2 * n)) * (μ̂_{1:k} - μ̂_{k+1:n}) ^ 2`. -/
theorem glrSplitStat_eq_twoSample_sq {Ω : Type*} (σ : ℝ) (X : ℕ → Ω → ℝ)
    {k n : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) (ω : Ω) :
    glrSplitStat σ X k n ω =
      ((k : ℝ) * ((n - k : ℕ) : ℝ)) / (2 * σ ^ 2 * (n : ℝ)) *
        (empiricalMean X 1 k ω - empiricalMean X (k + 1) n ω) ^ 2 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one (hk1.trans hkn.le))
  have hnat : (n : ℝ) = (k : ℝ) + ((n - k : ℕ) : ℝ) := by
    exact_mod_cast (Nat.add_sub_of_le hkn.le).symm
  have hmean : empiricalMean X 1 n ω =
      ((k : ℝ) * empiricalMean X 1 k ω +
        ((n - k : ℕ) : ℝ) * empiricalMean X (k + 1) n ω) / (n : ℝ) := by
    rw [eq_div_iff hn_pos.ne', mul_comm, mul_empiricalMean_one_split X hk1 hkn.le ω]
  rw [glrSplitStat_def, gaussianKL_def, gaussianKL_def, hmean]
  have h1 : empiricalMean X 1 k ω -
      ((k : ℝ) * empiricalMean X 1 k ω +
        ((n - k : ℕ) : ℝ) * empiricalMean X (k + 1) n ω) / (n : ℝ) =
      ((n - k : ℕ) : ℝ) * (empiricalMean X 1 k ω - empiricalMean X (k + 1) n ω) / (n : ℝ) := by
    rw [sub_div' hn_pos.ne', hnat]; ring
  have h2 : empiricalMean X (k + 1) n ω -
      ((k : ℝ) * empiricalMean X 1 k ω +
        ((n - k : ℕ) : ℝ) * empiricalMean X (k + 1) n ω) / (n : ℝ) =
      -(k : ℝ) * (empiricalMean X 1 k ω - empiricalMean X (k + 1) n ω) / (n : ℝ) := by
    rw [sub_div' hn_pos.ne', hnat]; ring
  rw [h1, h2]
  have hnum : (k : ℝ) * (((n - k : ℕ) : ℝ) *
        (empiricalMean X 1 k ω - empiricalMean X (k + 1) n ω) / (n : ℝ)) ^ 2 +
      ((n - k : ℕ) : ℝ) * (-(k : ℝ) *
        (empiricalMean X 1 k ω - empiricalMean X (k + 1) n ω) / (n : ℝ)) ^ 2 =
      ((k : ℝ) * ((n - k : ℕ) : ℝ) / (n : ℝ)) *
        (empiricalMean X 1 k ω - empiricalMean X (k + 1) n ω) ^ 2 := by
    rw [div_pow, div_pow]
    calc (k : ℝ) * ((((n - k : ℕ) : ℝ) *
            (empiricalMean X 1 k ω - empiricalMean X (k + 1) n ω)) ^ 2 / (n : ℝ) ^ 2) +
          ((n - k : ℕ) : ℝ) * ((-((k : ℝ)) *
            (empiricalMean X 1 k ω - empiricalMean X (k + 1) n ω)) ^ 2 / (n : ℝ) ^ 2)
        = (k : ℝ) * ((n - k : ℕ) : ℝ) * ((k : ℝ) + ((n - k : ℕ) : ℝ)) *
            (empiricalMean X 1 k ω - empiricalMean X (k + 1) n ω) ^ 2 / (n : ℝ) ^ 2 := by ring
      _ = (k : ℝ) * ((n - k : ℕ) : ℝ) * (n : ℝ) *
            (empiricalMean X 1 k ω - empiricalMean X (k + 1) n ω) ^ 2 / (n : ℝ) ^ 2 := by
            rw [← hnat]
      _ = ((k : ℝ) * ((n - k : ℕ) : ℝ) / (n : ℝ)) *
            (empiricalMean X 1 k ω - empiricalMean X (k + 1) n ω) ^ 2 := by
            rw [sq (n : ℝ), mul_right_comm _ (n : ℝ),
              mul_div_mul_right _ _ hn_pos.ne']
            ring
  calc (k : ℝ) * ((((n - k : ℕ) : ℝ) *
          (empiricalMean X 1 k ω - empiricalMean X (k + 1) n ω) / (n : ℝ)) ^ 2 / (2 * σ ^ 2)) +
        ((n - k : ℕ) : ℝ) * ((-((k : ℝ)) *
          (empiricalMean X 1 k ω - empiricalMean X (k + 1) n ω) / (n : ℝ)) ^ 2 / (2 * σ ^ 2))
      = ((k : ℝ) * (((n - k : ℕ) : ℝ) *
          (empiricalMean X 1 k ω - empiricalMean X (k + 1) n ω) / (n : ℝ)) ^ 2 +
        ((n - k : ℕ) : ℝ) * (-(k : ℝ) *
          (empiricalMean X 1 k ω - empiricalMean X (k + 1) n ω) / (n : ℝ)) ^ 2) / (2 * σ ^ 2) := by
        ring
    _ = (((k : ℝ) * ((n - k : ℕ) : ℝ) / (n : ℝ)) *
          (empiricalMean X 1 k ω - empiricalMean X (k + 1) n ω) ^ 2) / (2 * σ ^ 2) := by
        rw [hnum]
    _ = ((k : ℝ) * ((n - k : ℕ) : ℝ)) / (2 * σ ^ 2 * (n : ℝ)) *
          (empiricalMean X 1 k ω - empiricalMean X (k + 1) n ω) ^ 2 := by ring

/-! ### Kaufmann–Koolen mixture supermartingale and time-uniform concentration -/

/-- The Kaufmann–Koolen geometric-peeling constant
`c = (5 / 4) * log ((π ^ 2 / 3) / (log (5 / 4)) ^ 2)`. -/
noncomputable def kaufmannKoolenConst : ℝ :=
  (5 / 4 : ℝ) * Real.log ((Real.pi ^ 2 / 3) / (Real.log (5 / 4 : ℝ)) ^ 2)

/-- Definitional formula for `kaufmannKoolenConst`. -/
lemma kaufmannKoolenConst_def :
    kaufmannKoolenConst =
      (5 / 4 : ℝ) * Real.log ((Real.pi ^ 2 / 3) / (Real.log (5 / 4 : ℝ)) ^ 2) :=
  rfl

private lemma log_five_div_four_pos : 0 < Real.log (5 / 4 : ℝ) :=
  Real.log_pos (by norm_num)

private lemma log_five_div_four_le : Real.log (5 / 4 : ℝ) ≤ 1 / 4 := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 5 / 4)
  linarith

private lemma log_five_div_four_ge : (21 / 100 : ℝ) ≤ Real.log (5 / 4 : ℝ) := by
  rw [Real.le_log_iff_exp_le (by norm_num : (0 : ℝ) < 5 / 4)]
  have h1 : (93 / 100 : ℝ) ≤ Real.exp (-7 / 100 : ℝ) := by
    have h := Real.add_one_le_exp (-7 / 100 : ℝ)
    linarith
  have h2 : (4 / 5 : ℝ) ≤ Real.exp (-21 / 100 : ℝ) := by
    have hpow : (Real.exp (-7 / 100 : ℝ)) ^ 3 = Real.exp (-21 / 100 : ℝ) := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [← hpow]
    calc (4 / 5 : ℝ) ≤ (93 / 100 : ℝ) ^ 3 := by norm_num
      _ ≤ (Real.exp (-7 / 100 : ℝ)) ^ 3 := pow_le_pow_left₀ (by norm_num) h1 3
  have h3 : Real.exp (21 / 100 : ℝ) = (Real.exp (-21 / 100 : ℝ))⁻¹ := by
    rw [show (-21 / 100 : ℝ) = -(21 / 100 : ℝ) by ring, Real.exp_neg, inv_inv]
  rw [h3]
  calc (Real.exp (-21 / 100 : ℝ))⁻¹ ≤ (4 / 5 : ℝ)⁻¹ :=
        inv_anti₀ (by norm_num) h2
    _ = 5 / 4 := by norm_num

/-- **Numerical upper bound on the Kaufmann–Koolen constant**: `kaufmannKoolenConst ≤ 11 / 2`. -/
theorem kaufmannKoolenConst_le : kaufmannKoolenConst ≤ 11 / 2 := by
  rw [kaufmannKoolenConst_def]
  have hlog : Real.log ((Real.pi ^ 2 / 3) / (Real.log (5 / 4 : ℝ)) ^ 2) ≤ 22 / 5 := by
    have hlog_ge := log_five_div_four_ge
    have hlog_pos : 0 < Real.log (5 / 4 : ℝ) := log_five_div_four_pos
    have hpi : Real.pi < 63 / 20 := by
      have h := Real.pi_lt_d2
      norm_num at h ⊢
      exact h
    have hpi_pos : 0 < Real.pi := Real.pi_pos
    have harg_pos : 0 < (Real.pi ^ 2 / 3) / (Real.log (5 / 4 : ℝ)) ^ 2 := by positivity
    rw [Real.log_le_iff_le_exp harg_pos]
    have harg_le : (Real.pi ^ 2 / 3) / (Real.log (5 / 4 : ℝ)) ^ 2 ≤ 75 := by
      calc (Real.pi ^ 2 / 3) / (Real.log (5 / 4 : ℝ)) ^ 2
          ≤ ((63 / 20 : ℝ) ^ 2 / 3) / (21 / 100 : ℝ) ^ 2 := by
            refine div_le_div₀ (by positivity) ?_ (by positivity) ?_
            · exact div_le_div_of_nonneg_right (sq_le_sq' (by linarith) hpi.le) (by norm_num)
            · exact pow_le_pow_left₀ (by norm_num) hlog_ge 2
        _ = 75 := by norm_num
    have hexp_ge : (717081 / 240000 : ℝ) ≤ Real.exp (11 / 10 : ℝ) := by
      have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 11 / 10) 5
      have hval : (∑ i ∈ Finset.range 5, (11 / 10 : ℝ) ^ i / (i.factorial : ℝ)) =
          717081 / 240000 := by
        simp [Finset.sum_range_succ, Nat.factorial]
        norm_num
      linarith
    have hexp22 : (75 : ℝ) ≤ Real.exp (22 / 5 : ℝ) := by
      have hpow : (Real.exp (11 / 10 : ℝ)) ^ 4 = Real.exp (22 / 5 : ℝ) := by
        rw [← Real.exp_nat_mul]
        norm_num
      rw [← hpow]
      calc (75 : ℝ) ≤ (717081 / 240000 : ℝ) ^ 4 := by norm_num
        _ ≤ (Real.exp (11 / 10 : ℝ)) ^ 4 := pow_le_pow_left₀ (by norm_num) hexp_ge 4
    exact harg_le.trans hexp22
  linarith

/-- The logarithmic-boundary Kullback–Leibler process
`Y_n(ω) = n * D(μ̂_{1:n}(ω); μ) - 3 * log (1 + log n)`. -/
noncomputable def mixProcess {Ω : Type*} (σ μ : ℝ) (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  (n : ℝ) * gaussianKL σ (empiricalMean X 1 n ω) μ - 3 * Real.log (1 + Real.log (n : ℝ))

/-- Definitional formula for `mixProcess`. -/
lemma mixProcess_def {Ω : Type*} (σ μ : ℝ) (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    mixProcess σ μ X n ω =
      (n : ℝ) * gaussianKL σ (empiricalMean X 1 n ω) μ - 3 * Real.log (1 + Real.log (n : ℝ)) :=
  rfl

/-- Geometric-grid slice threshold `u_k(x) = x + (5 / 4) * log ((π ^ 2 / 3) * (k + 1) ^ 2)` for the
`k`-th slice of the Kaufmann–Koolen mixture supermartingale. -/
noncomputable def sliceThreshold (x : ℝ) (k : ℕ) : ℝ :=
  x + (5 / 4 : ℝ) * Real.log ((Real.pi ^ 2 / 3) * ((k + 1 : ℕ) : ℝ) ^ 2)

/-- Geometric-grid slice tilt parameter `λ_k = √(2 * u_k(x) / (σ ^ 2 * (5 / 4) ^ (k + 1)))`. -/
noncomputable def sliceTilt (σ x : ℝ) (k : ℕ) : ℝ :=
  Real.sqrt (2 * sliceThreshold x k / (σ ^ 2 * (5 / 4 : ℝ) ^ (k + 1)))

/-- Prior weight `w_k = 3 / (π ^ 2 * (k + 1) ^ 2)` assigned to each sign of slice `k` in the
Kaufmann–Koolen mixture supermartingale. -/
noncomputable def sliceWeight (k : ℕ) : ℝ :=
  3 / (Real.pi ^ 2 * ((k + 1 : ℕ) : ℝ) ^ 2)

private lemma sliceWeight_pos (k : ℕ) : 0 < sliceWeight k := by
  dsimp only [sliceWeight]
  have hpi : 0 < Real.pi := Real.pi_pos
  positivity

private lemma sliceWeight_nonneg (k : ℕ) : 0 ≤ sliceWeight k :=
  (sliceWeight_pos k).le

private lemma hasSum_two_mul_sliceWeight :
    HasSum (fun k : ℕ ↦ 2 * sliceWeight k) 1 := by
  have hzeta := (hasSum_nat_add_iff' 1).mpr hasSum_zeta_two
  simp only [Finset.sum_range_one, Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, div_zero, sub_zero] at hzeta
  have hmul := hzeta.mul_left (6 / Real.pi ^ 2)
  have hpi : Real.pi ^ 2 ≠ 0 := pow_ne_zero 2 Real.pi_ne_zero
  have hrhs : (6 / Real.pi ^ 2) * (Real.pi ^ 2 / 6) = 1 := by
    field_simp
  rw [hrhs] at hmul
  refine hmul.congr_fun fun k ↦ ?_
  dsimp only [sliceWeight]
  ring

private lemma summable_sliceWeight : Summable sliceWeight := by
  have h := hasSum_two_mul_sliceWeight.summable.mul_left (1 / 2 : ℝ)
  refine h.congr fun k ↦ ?_
  ring

private lemma one_lt_pi_sq_div_three_mul_sq (k : ℕ) :
    1 < (Real.pi ^ 2 / 3) * ((k + 1 : ℕ) : ℝ) ^ 2 := by
  have hpi : 3 < Real.pi := Real.pi_gt_three
  have hk : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
  have hk2 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) ^ 2 := by nlinarith
  have hpi2 : (3 : ℝ) < Real.pi ^ 2 / 3 := by nlinarith
  nlinarith

private lemma sliceThreshold_pos {x : ℝ} (hx : 0 < x) (k : ℕ) :
    0 < sliceThreshold x k := by
  dsimp only [sliceThreshold]
  have hlog : 0 < Real.log ((Real.pi ^ 2 / 3) * ((k + 1 : ℕ) : ℝ) ^ 2) :=
    Real.log_pos (one_lt_pi_sq_div_three_mul_sq k)
  linarith

private lemma sliceTilt_le_bound (σ x : ℝ) (k : ℕ) :
    sliceTilt σ x k ≤
      Real.sqrt ((2 * (|x| + (5 / 4 : ℝ) * Real.log (Real.pi ^ 2 / 3) + 10)) / σ ^ 2) := by
  by_cases hσ : σ = 0
  · simp [sliceTilt, hσ]
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_ne_zero hσ
  dsimp only [sliceTilt]
  refine Real.sqrt_le_sqrt ?_
  have hpow_pos : (0 : ℝ) < (5 / 4 : ℝ) ^ (k + 1) := by positivity
  have hpow1 : (1 : ℝ) ≤ (5 / 4 : ℝ) ^ (k + 1) :=
    one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 5 / 4)
  have hbern : 1 + (k : ℝ) * (1 / 4 : ℝ) ≤ (5 / 4 : ℝ) ^ k := by
    have h := one_add_mul_le_pow (by norm_num : (-2 : ℝ) ≤ 1 / 4) k
    norm_num at h
    exact h
  have hk_le : ((k + 1 : ℕ) : ℝ) ≤ 4 * (5 / 4 : ℝ) ^ (k + 1) := by
    have hpow_le : (5 / 4 : ℝ) ^ k ≤ (5 / 4 : ℝ) ^ (k + 1) := by
      rw [pow_succ]
      linarith [(by positivity : (0 : ℝ) ≤ (5 / 4 : ℝ) ^ k)]
    push_cast
    linarith
  have hlog_k : Real.log ((k + 1 : ℕ) : ℝ) ≤ 4 * (5 / 4 : ℝ) ^ (k + 1) := by
    have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    calc Real.log ((k + 1 : ℕ) : ℝ) ≤ ((k + 1 : ℕ) : ℝ) - 1 :=
          Real.log_le_sub_one_of_pos hk_pos
      _ ≤ 4 * (5 / 4 : ℝ) ^ (k + 1) := by linarith
  have hpi_pos : 0 < Real.pi ^ 2 / 3 := by
    have := Real.pi_pos; positivity
  have hlog_split : Real.log ((Real.pi ^ 2 / 3) * ((k + 1 : ℕ) : ℝ) ^ 2) =
      Real.log (Real.pi ^ 2 / 3) + 2 * Real.log ((k + 1 : ℕ) : ℝ) := by
    have hk_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    rw [Real.log_mul hpi_pos.ne' (pow_ne_zero 2 hk_ne), Real.log_pow, Nat.cast_ofNat]
  have hpi_log_nn : 0 ≤ Real.log (Real.pi ^ 2 / 3) :=
    Real.log_nonneg (by have := Real.pi_gt_three; nlinarith)
  have hu_le : sliceThreshold x k ≤
      (|x| + (5 / 4 : ℝ) * Real.log (Real.pi ^ 2 / 3) + 10) * (5 / 4 : ℝ) ^ (k + 1) := by
    dsimp only [sliceThreshold]
    rw [hlog_split]
    have hx_le : x ≤ |x| * (5 / 4 : ℝ) ^ (k + 1) :=
      (le_abs_self x).trans (le_mul_of_one_le_right (abs_nonneg x) hpow1)
    have hpi_le : (5 / 4 : ℝ) * Real.log (Real.pi ^ 2 / 3) ≤
        ((5 / 4 : ℝ) * Real.log (Real.pi ^ 2 / 3)) * (5 / 4 : ℝ) ^ (k + 1) :=
      le_mul_of_one_le_right (by positivity) hpow1
    linarith
  rw [div_le_iff₀ (mul_pos hσ2 hpow_pos)]
  calc 2 * sliceThreshold x k
      ≤ 2 * ((|x| + (5 / 4 : ℝ) * Real.log (Real.pi ^ 2 / 3) + 10) * (5 / 4 : ℝ) ^ (k + 1)) := by
        linarith
    _ = 2 * (|x| + (5 / 4 : ℝ) * Real.log (Real.pi ^ 2 / 3) + 10) / σ ^ 2 *
          (σ ^ 2 * (5 / 4 : ℝ) ^ (k + 1)) := by
        field_simp

/-- The explicit Kaufmann–Koolen countable mixture process associated with observations `X`,
scale `σ`, center `μ`, and threshold `x`:
`Z_n(ω) = ∑' k : ℕ, (3 / (π ^ 2 * (k + 1) ^ 2)) * (M_{k,+}(n, ω) + M_{k,-}(n, ω))`. -/
noncomputable def kaufmannKoolenMixtureProcess {Ω : Type*} (σ μ x : ℝ) (X : ℕ → Ω → ℝ)
    (n : ℕ) (ω : Ω) : ℝ :=
  ∑' k : ℕ, sliceWeight k *
    (subgaussianExpProcess (fun i ω' ↦ X (i + 1) ω' - μ) (σ ^ 2) (sliceTilt σ x k) n ω +
      subgaussianExpProcess (fun i ω' ↦ X (i + 1) ω' - μ) (σ ^ 2) (-sliceTilt σ x k) n ω)

/-- Definitional formula for `kaufmannKoolenMixtureProcess`. -/
lemma kaufmannKoolenMixtureProcess_def {Ω : Type*} (σ μ x : ℝ) (X : ℕ → Ω → ℝ)
    (n : ℕ) (ω : Ω) :
    kaufmannKoolenMixtureProcess σ μ x X n ω =
      ∑' k : ℕ, sliceWeight k *
        (subgaussianExpProcess (fun i ω' ↦ X (i + 1) ω' - μ) (σ ^ 2) (sliceTilt σ x k) n ω +
          subgaussianExpProcess (fun i ω' ↦ X (i + 1) ω' - μ) (σ ^ 2) (-sliceTilt σ x k) n ω) :=
  rfl

private lemma summable_kaufmannKoolenMixture_term {Ω : Type*} (σ μ x : ℝ) (X : ℕ → Ω → ℝ)
    (n : ℕ) (ω : Ω) :
    Summable fun k : ℕ ↦ sliceWeight k *
      (subgaussianExpProcess (fun i ω' ↦ X (i + 1) ω' - μ) (σ ^ 2) (sliceTilt σ x k) n ω +
        subgaussianExpProcess (fun i ω' ↦ X (i + 1) ω' - μ) (σ ^ 2) (-sliceTilt σ x k) n ω) := by
  let Y : ℕ → Ω → ℝ := fun i ω' ↦ X (i + 1) ω' - μ
  let Λ : ℝ := Real.sqrt ((2 * (|x| + (5 / 4 : ℝ) * Real.log (Real.pi ^ 2 / 3) + 10)) / σ ^ 2)
  let S : ℝ := ∑ i ∈ Finset.range n, Y i ω
  refine Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (sliceWeight_nonneg k)
      (add_nonneg (subgaussianExpProcess_nonneg _ _ _ _ _)
        (subgaussianExpProcess_nonneg _ _ _ _ _)))
    (fun k ↦ ?_) (summable_sliceWeight.mul_right (2 * Real.exp (Λ * |S|)))
  refine mul_le_mul_of_nonneg_left ?_ (sliceWeight_nonneg k)
  have hlam_nn : 0 ≤ sliceTilt σ x k := Real.sqrt_nonneg _
  have hlam_le : sliceTilt σ x k ≤ Λ := sliceTilt_le_bound σ x k
  have h1 : subgaussianExpProcess Y (σ ^ 2) (sliceTilt σ x k) n ω ≤ Real.exp (Λ * |S|) := by
    rw [subgaussianExpProcess_def, Real.exp_le_exp]
    have hdrift : 0 ≤ σ ^ 2 * (sliceTilt σ x k) ^ 2 * (n : ℝ) / 2 := by positivity
    have hmul : sliceTilt σ x k * S ≤ Λ * |S| :=
      (le_abs_self _).trans ((abs_mul _ _).le.trans
        (by rw [abs_of_nonneg hlam_nn]; exact mul_le_mul_of_nonneg_right hlam_le (abs_nonneg S)))
    linarith
  have h2 : subgaussianExpProcess Y (σ ^ 2) (-sliceTilt σ x k) n ω ≤ Real.exp (Λ * |S|) := by
    rw [subgaussianExpProcess_def, Real.exp_le_exp]
    have hdrift : 0 ≤ σ ^ 2 * (-sliceTilt σ x k) ^ 2 * (n : ℝ) / 2 := by positivity
    have hmul : -sliceTilt σ x k * S ≤ Λ * |S| :=
      (le_abs_self _).trans ((abs_mul _ _).le.trans
        (by rw [abs_neg, abs_of_nonneg hlam_nn]
            exact mul_le_mul_of_nonneg_right hlam_le (abs_nonneg S)))
    linarith
  linarith

/-- At horizon `0`, `kaufmannKoolenMixtureProcess σ μ x X 0 ω = 1`. -/
@[simp, grind =]
theorem kaufmannKoolenMixtureProcess_zero {Ω : Type*} (σ μ x : ℝ) (X : ℕ → Ω → ℝ) (ω : Ω) :
    kaufmannKoolenMixtureProcess σ μ x X 0 ω = 1 := by
  simp only [kaufmannKoolenMixtureProcess_def, subgaussianExpProcess_zero, Pi.one_apply]
  have h : (fun k : ℕ ↦ sliceWeight k * ((1 : ℝ) + 1)) = fun k : ℕ ↦ 2 * sliceWeight k := by
    ext k; ring
  rw [h, hasSum_two_mul_sliceWeight.tsum_eq]

/-- Every coordinate of `kaufmannKoolenMixtureProcess` is nonnegative everywhere. -/
theorem kaufmannKoolenMixtureProcess_nonneg {Ω : Type*} (σ μ x : ℝ) (X : ℕ → Ω → ℝ)
    (n : ℕ) (ω : Ω) :
    0 ≤ kaufmannKoolenMixtureProcess σ μ x X n ω :=
  tsum_nonneg fun k ↦ mul_nonneg (sliceWeight_nonneg k)
    (add_nonneg (subgaussianExpProcess_nonneg _ _ _ _ _)
      (subgaussianExpProcess_nonneg _ _ _ _ _))

/-- **Level-set inclusion for `kaufmannKoolenMixtureProcess`**: for `0 < σ`, `0 < x`, and `1 ≤ n`,
`{ω | x ≤ mixProcess σ μ X n ω - kaufmannKoolenConst} ⊆
  {ω | Real.exp (4 * x / 5) ≤ kaufmannKoolenMixtureProcess σ μ x X n ω}`. -/
theorem mixProcess_ge_subset_kaufmannKoolenMixtureProcess {Ω : Type*} {σ : ℝ} (hσ : 0 < σ)
    (μ : ℝ) {x : ℝ} (hx : 0 < x) (X : ℕ → Ω → ℝ) {n : ℕ} (hn1 : 1 ≤ n) :
    {ω | x ≤ mixProcess σ μ X n ω - kaufmannKoolenConst} ⊆
      {ω | Real.exp (4 * x / 5) ≤ kaufmannKoolenMixtureProcess σ μ x X n ω} := by
  intro ω hω
  simp only [Set.mem_ofPred_eq] at hω ⊢
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hlog_n_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn_ge1
  have hlog54_pos : 0 < Real.log (5 / 4 : ℝ) := log_five_div_four_pos
  have hlog54_le1 : Real.log (5 / 4 : ℝ) ≤ 1 := log_five_div_four_le.trans (by norm_num)
  let q : ℝ := Real.log (n : ℝ) / Real.log (5 / 4 : ℝ)
  have hq_nn : 0 ≤ q := div_nonneg hlog_n_nn hlog54_pos.le
  let k : ℕ := Nat.floor q
  have hk_le : (k : ℝ) ≤ q := Nat.floor_le hq_nn
  have hq_lt : q < (k : ℝ) + 1 := Nat.lt_floor_add_one q
  have hpow_lo : (5 / 4 : ℝ) ^ k ≤ (n : ℝ) := by
    have h1 : (k : ℝ) * Real.log (5 / 4 : ℝ) ≤ Real.log (n : ℝ) :=
      (le_div_iff₀ hlog54_pos).mp hk_le
    rw [← Real.exp_log (by positivity : (0 : ℝ) < (5 / 4 : ℝ) ^ k),
      ← Real.exp_log hn_pos, Real.log_pow, Real.exp_le_exp]
    exact h1
  have hpow_hi : (n : ℝ) ≤ (5 / 4 : ℝ) ^ (k + 1) := by
    have h1 : Real.log (n : ℝ) ≤ ((k + 1 : ℕ) : ℝ) * Real.log (5 / 4 : ℝ) := by
      push_cast; exact ((div_lt_iff₀ hlog54_pos).mp hq_lt).le
    rw [← Real.exp_log hn_pos, ← Real.exp_log (by positivity : (0 : ℝ) < (5 / 4 : ℝ) ^ (k + 1)),
      Real.log_pow, Real.exp_le_exp]
    exact h1
  have hk1_le : ((k + 1 : ℕ) : ℝ) ≤ (1 + Real.log (n : ℝ)) / Real.log (5 / 4 : ℝ) := by
    rw [le_div_iff₀ hlog54_pos]
    have h1 : (k : ℝ) * Real.log (5 / 4 : ℝ) ≤ Real.log (n : ℝ) :=
      (le_div_iff₀ hlog54_pos).mp hk_le
    push_cast
    linarith
  have hpen_le : (5 / 4 : ℝ) * Real.log ((Real.pi ^ 2 / 3) * ((k + 1 : ℕ) : ℝ) ^ 2) ≤
      kaufmannKoolenConst + 3 * Real.log (1 + Real.log (n : ℝ)) := by
    have hpi_pos : 0 < Real.pi ^ 2 / 3 := by have := Real.pi_pos; positivity
    have h1log_pos : 0 < 1 + Real.log (n : ℝ) := by linarith
    have h1log_nn : 0 ≤ Real.log (1 + Real.log (n : ℝ)) :=
      Real.log_nonneg (by linarith)
    have harg_le : (Real.pi ^ 2 / 3) * ((k + 1 : ℕ) : ℝ) ^ 2 ≤
        ((Real.pi ^ 2 / 3) / (Real.log (5 / 4 : ℝ)) ^ 2) * (1 + Real.log (n : ℝ)) ^ 2 := by
      have hsq : ((k + 1 : ℕ) : ℝ) ^ 2 ≤
          (1 + Real.log (n : ℝ)) ^ 2 / (Real.log (5 / 4 : ℝ)) ^ 2 := by
        rw [← div_pow]
        exact pow_le_pow_left₀ (by positivity) hk1_le 2
      calc (Real.pi ^ 2 / 3) * ((k + 1 : ℕ) : ℝ) ^ 2
          ≤ (Real.pi ^ 2 / 3) * ((1 + Real.log (n : ℝ)) ^ 2 / (Real.log (5 / 4 : ℝ)) ^ 2) :=
            mul_le_mul_of_nonneg_left hsq hpi_pos.le
        _ = ((Real.pi ^ 2 / 3) / (Real.log (5 / 4 : ℝ)) ^ 2) * (1 + Real.log (n : ℝ)) ^ 2 := by
            ring
    have hlog_le : Real.log ((Real.pi ^ 2 / 3) * ((k + 1 : ℕ) : ℝ) ^ 2) ≤
        Real.log ((Real.pi ^ 2 / 3) / (Real.log (5 / 4 : ℝ)) ^ 2) +
          2 * Real.log (1 + Real.log (n : ℝ)) := by
      calc Real.log ((Real.pi ^ 2 / 3) * ((k + 1 : ℕ) : ℝ) ^ 2)
          ≤ Real.log (((Real.pi ^ 2 / 3) / (Real.log (5 / 4 : ℝ)) ^ 2) *
              (1 + Real.log (n : ℝ)) ^ 2) :=
            Real.log_le_log (by positivity) harg_le
        _ = Real.log ((Real.pi ^ 2 / 3) / (Real.log (5 / 4 : ℝ)) ^ 2) +
              2 * Real.log (1 + Real.log (n : ℝ)) := by
            rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Nat.cast_ofNat]
    rw [kaufmannKoolenConst_def]
    linarith
  have hu_le_kl : sliceThreshold x k ≤ (n : ℝ) * gaussianKL σ (empiricalMean X 1 n ω) μ := by
    dsimp only [sliceThreshold]
    rw [mixProcess_def] at hω
    linarith
  let Y : ℕ → Ω → ℝ := fun i ω' ↦ X (i + 1) ω' - μ
  let S : ℝ := ∑ i ∈ Finset.range n, Y i ω
  have hS_eq : S = (n : ℝ) * (empiricalMean X 1 n ω - μ) := by
    dsimp only [S, Y]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hbij : ∑ i ∈ Finset.range n, X (i + 1) ω = ∑ j ∈ Finset.Icc 1 n, X j ω := by
      refine Finset.sum_bij (fun i _ ↦ i + 1) ?_ ?_ ?_ ?_
      · intro i hi; rw [Finset.mem_range] at hi; rw [Finset.mem_Icc]; omega
      · intro i₁ _ i₂ _ h; omega
      · intro j hj; rw [Finset.mem_Icc] at hj
        exact ⟨j - 1, Finset.mem_range.mpr (by omega), by omega⟩
      · intro _ _; rfl
    rw [hbij, ← mul_empiricalMean_one_eq_sum X n ω]
    ring
  have hS_sq : 2 * σ ^ 2 * (n : ℝ) * sliceThreshold x k ≤ S ^ 2 := by
    have hkl : (n : ℝ) * gaussianKL σ (empiricalMean X 1 n ω) μ =
        S ^ 2 / (2 * σ ^ 2 * (n : ℝ)) := by
      rw [gaussianKL_def, hS_eq]
      have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
      have hσ_ne : σ ≠ 0 := hσ.ne'
      field_simp
    have h2σn : 0 < 2 * σ ^ 2 * (n : ℝ) := by positivity
    rw [hkl, le_div_iff₀ h2σn] at hu_le_kl
    linarith
  have hS_abs : Real.sqrt (2 * σ ^ 2 * (n : ℝ) * sliceThreshold x k) ≤ |S| := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt hS_sq
  let s : ℝ := (n : ℝ) / (5 / 4 : ℝ) ^ (k + 1)
  have hs_lo : (4 / 5 : ℝ) ≤ s := by
    dsimp only [s]
    rw [le_div_iff₀ (by positivity)]
    calc (4 / 5 : ℝ) * (5 / 4 : ℝ) ^ (k + 1) = (5 / 4 : ℝ) ^ k := by rw [pow_succ]; ring
      _ ≤ (n : ℝ) := hpow_lo
  have hs_hi : s ≤ 1 := by
    dsimp only [s]
    exact (div_le_one (by positivity)).mpr hpow_hi
  have hs_nn : 0 ≤ s := by linarith
  have hs_sqrt : s ≤ Real.sqrt s := by
    calc s = Real.sqrt (s ^ 2) := (Real.sqrt_sq hs_nn).symm
      _ ≤ Real.sqrt s := Real.sqrt_le_sqrt (by nlinarith)
  have hu_pos : 0 < sliceThreshold x k := sliceThreshold_pos hx k
  have hquad : (4 / 5 : ℝ) * sliceThreshold x k ≤
      sliceTilt σ x k * |S| - σ ^ 2 * (sliceTilt σ x k) ^ 2 * (n : ℝ) / 2 := by
    have hlam_nn : 0 ≤ sliceTilt σ x k := Real.sqrt_nonneg _
    have hmul : sliceTilt σ x k * Real.sqrt (2 * σ ^ 2 * (n : ℝ) * sliceThreshold x k) =
        2 * sliceThreshold x k * Real.sqrt s := by
      dsimp only [sliceTilt, s]
      rw [← Real.sqrt_mul (by positivity)]
      have harg : (2 * sliceThreshold x k / (σ ^ 2 * (5 / 4 : ℝ) ^ (k + 1))) *
          (2 * σ ^ 2 * (n : ℝ) * sliceThreshold x k) =
          (2 * sliceThreshold x k) ^ 2 * ((n : ℝ) / (5 / 4 : ℝ) ^ (k + 1)) := by
        have hσ_ne : σ ^ 2 ≠ 0 := (sq_pos_of_pos hσ).ne'
        field_simp
      rw [harg, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    have hsq_lam : σ ^ 2 * (sliceTilt σ x k) ^ 2 * (n : ℝ) / 2 = sliceThreshold x k * s := by
      dsimp only [sliceTilt, s]
      rw [Real.sq_sqrt (by positivity)]
      have hσ_ne : σ ^ 2 ≠ 0 := (sq_pos_of_pos hσ).ne'
      field_simp
    have hstep1 : sliceTilt σ x k * Real.sqrt (2 * σ ^ 2 * (n : ℝ) * sliceThreshold x k) ≤
        sliceTilt σ x k * |S| :=
      mul_le_mul_of_nonneg_left hS_abs hlam_nn
    nlinarith
  have hexp_slice : Real.exp (4 * x / 5) ≤
      sliceWeight k *
        (subgaussianExpProcess Y (σ ^ 2) (sliceTilt σ x k) n ω +
          subgaussianExpProcess Y (σ ^ 2) (-sliceTilt σ x k) n ω) := by
    have h45 : (4 / 5 : ℝ) * sliceThreshold x k =
        4 * x / 5 + Real.log ((Real.pi ^ 2 / 3) * ((k + 1 : ℕ) : ℝ) ^ 2) := by
      dsimp only [sliceThreshold]; ring
    have hexp_abs :
        Real.exp (sliceTilt σ x k * |S| - σ ^ 2 * (sliceTilt σ x k) ^ 2 * (n : ℝ) / 2) ≤
        subgaussianExpProcess Y (σ ^ 2) (sliceTilt σ x k) n ω +
          subgaussianExpProcess Y (σ ^ 2) (-sliceTilt σ x k) n ω := by
      rw [subgaussianExpProcess_def, subgaussianExpProcess_def]
      rcases le_total 0 S with hS0 | hS0
      · rw [abs_of_nonneg hS0]
        linarith [Real.exp_pos (-sliceTilt σ x k * S -
          σ ^ 2 * (-sliceTilt σ x k) ^ 2 * (n : ℝ) / 2)]
      · rw [abs_of_nonpos hS0]
        have heq : sliceTilt σ x k * (-S) - σ ^ 2 * (sliceTilt σ x k) ^ 2 * (n : ℝ) / 2 =
            -sliceTilt σ x k * S - σ ^ 2 * (-sliceTilt σ x k) ^ 2 * (n : ℝ) / 2 := by ring
        rw [heq]
        linarith [Real.exp_pos (sliceTilt σ x k * S -
          σ ^ 2 * (sliceTilt σ x k) ^ 2 * (n : ℝ) / 2)]
    have hexp_prod : Real.exp ((4 / 5 : ℝ) * sliceThreshold x k) =
        Real.exp (4 * x / 5) * ((Real.pi ^ 2 / 3) * ((k + 1 : ℕ) : ℝ) ^ 2) := by
      rw [h45, Real.exp_add, Real.exp_log (lt_trans zero_lt_one (one_lt_pi_sq_div_three_mul_sq k))]
    have hle1 : Real.exp (4 * x / 5) * ((Real.pi ^ 2 / 3) * ((k + 1 : ℕ) : ℝ) ^ 2) ≤
        subgaussianExpProcess Y (σ ^ 2) (sliceTilt σ x k) n ω +
          subgaussianExpProcess Y (σ ^ 2) (-sliceTilt σ x k) n ω := by
      rw [← hexp_prod]
      exact (Real.exp_le_exp.mpr hquad).trans hexp_abs
    have hmul := mul_le_mul_of_nonneg_left hle1 (sliceWeight_nonneg k)
    have hcancel : sliceWeight k *
        (Real.exp (4 * x / 5) * ((Real.pi ^ 2 / 3) * ((k + 1 : ℕ) : ℝ) ^ 2)) =
        Real.exp (4 * x / 5) := by
      dsimp only [sliceWeight]
      have hpi : Real.pi ^ 2 ≠ 0 := pow_ne_zero 2 Real.pi_ne_zero
      have hk_ne : ((k + 1 : ℕ) : ℝ) ^ 2 ≠ 0 := by positivity
      field_simp
    rwa [hcancel] at hmul
  rw [kaufmannKoolenMixtureProcess_def]
  exact hexp_slice.trans ((summable_kaufmannKoolenMixture_term σ μ x X n ω).le_tsum k
    fun j _ ↦ mul_nonneg (sliceWeight_nonneg j)
      (add_nonneg (subgaussianExpProcess_nonneg _ _ _ _ _)
        (subgaussianExpProcess_nonneg _ _ _ _ _)))

private lemma isTestSupermartingale_subgaussianExpProcess_of_iIndepFun
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : ℕ → Ω → ℝ} (hY_meas : ∀ k, Measurable (Y k)) (hindep : iIndepFun Y P)
    {σ : ℝ} (hsubG : ∀ k, HasSubgaussianMGF (Y k) (Real.toNNReal (σ ^ 2)) P)
    (lam : ℝ) :
    IsTestSupermartingale (subgaussianExpProcess Y (σ ^ 2) lam)
      (prefixFiltration Y hY_meas) P := by
  let ℱ := prefixFiltration Y hY_meas
  have hY_adp : ∀ k, StronglyMeasurable[ℱ (k + 1)] (Y k) :=
    fun k ↦ (measurable_prefixFiltration_succ Y hY_meas k).stronglyMeasurable
  have hY_int : ∀ k, Integrable (fun ω ↦ Real.exp (lam * Y k ω)) P :=
    fun k ↦ (hsubG k).integrable_exp_mul lam
  have hmgf : ∀ k, P[fun ω ↦ Real.exp (lam * Y k ω) | ℱ k] ≤ᵐ[P]
      fun _ ↦ Real.exp (σ ^ 2 * lam ^ 2 / 2) := by
    intro k
    have hce := condExp_comp_of_indep hY_adp (hindep.indep_prefixFiltration hY_meas)
      (fun u ↦ Real.exp (lam * u)) (measurable_const_mul lam).exp k
    filter_upwards [hce] with ω hω
    rw [hω]
    have hle := (hsubG k).mgf_le lam
    rwa [Real.coe_toNNReal (σ ^ 2) (sq_nonneg σ)] at hle
  exact isTestSupermartingale_subgaussianExpProcess hY_adp hY_int hmgf

private lemma isTestSupermartingale_tsum
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ} {P : Measure Ω}
    [IsProbabilityMeasure P] {F : ℕ → ℕ → Ω → ℝ}
    (hF_sm : ∀ k, Supermartingale (F k) ℱ P)
    (hF_nn : ∀ k n ω, 0 ≤ F k n ω)
    (hF_sum : ∀ n ω, Summable (fun k ↦ F k n ω))
    (hF_zero : ∀ ω, HasSum (fun k ↦ F k 0 ω) 1) :
    IsTestSupermartingale (fun n ω ↦ ∑' k : ℕ, F k n ω) ℱ P := by
  let Z : ℕ → Ω → ℝ := fun n ω ↦ ∑' k : ℕ, F k n ω
  have hZ_adp : StronglyAdapted ℱ Z := fun n ↦
    stronglyMeasurable_of_tendsto atTop
      (fun N ↦ Finset.stronglyMeasurable_fun_sum (Finset.range N)
        fun k _ ↦ (hF_sm k).stronglyAdapted n)
      (tendsto_pi_nhds.mpr fun ω ↦ (hF_sum n ω).hasSum.tendsto_sum_nat)
  have hZ_nn (n : ℕ) : 0 ≤ᵐ[P] Z n :=
    Eventually.of_forall fun ω ↦ tsum_nonneg fun k ↦ hF_nn k n ω
  have hF_ae_nn (k n : ℕ) : 0 ≤ᵐ[P] F k n :=
    Eventually.of_forall fun ω ↦ hF_nn k n ω
  have hZ0_eq : Z 0 = fun _ ↦ 1 := funext fun ω ↦ (hF_zero ω).tsum_eq
  have hl_ind (n : ℕ) {s : Set Ω} (hs : MeasurableSet[mΩ] s) :
      ∫⁻ ω, ENNReal.ofReal (s.indicator (Z n) ω) ∂P =
        ∑' k : ℕ, ∫⁻ ω, ENNReal.ofReal (s.indicator (F k n) ω) ∂P := by
    have hpt : ∀ ω, ENNReal.ofReal (s.indicator (Z n) ω) =
        ∑' k : ℕ, ENNReal.ofReal (s.indicator (F k n) ω) := fun ω ↦ by
      by_cases hω : ω ∈ s
      · simp only [Z, Set.indicator_of_mem hω]
        exact ENNReal.ofReal_tsum_of_nonneg (fun k ↦ hF_nn k n ω) (hF_sum n ω)
      · simp [hω]
    simp_rw [hpt]
    exact lintegral_tsum fun k ↦
      ((((hF_sm k).stronglyAdapted n).mono (ℱ.le n)).indicator hs).aemeasurable.ennreal_ofReal
  have hZ_int (n : ℕ) : Integrable (Z n) P := by
    refine ⟨(hZ_adp n).mono (ℱ.le n) |>.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (hZ_nn n)]
    have huniv := hl_ind n MeasurableSet.univ
    simp only [Set.indicator_univ] at huniv
    rw [huniv]
    have hle0 : (∑' k : ℕ, ∫⁻ ω, ENNReal.ofReal (F k n ω) ∂P) ≤
        ∑' k : ℕ, ∫⁻ ω, ENNReal.ofReal (F k 0 ω) ∂P := by
      refine tsum_le_tsum fun k ↦ ?_
      rw [← ofReal_integral_eq_lintegral_ofReal ((hF_sm k).integrable n) (hF_ae_nn k n),
        ← ofReal_integral_eq_lintegral_ofReal ((hF_sm k).integrable 0) (hF_ae_nn k 0)]
      exact ENNReal.ofReal_le_ofReal <| by
        simpa only [Measure.restrict_univ] using
          (hF_sm k).setIntegral_le (Nat.zero_le n) (@MeasurableSet.univ Ω (ℱ 0))
    have h0_eq : (∑' k : ℕ, ∫⁻ ω, ENNReal.ofReal (F k 0 ω) ∂P) = 1 := by
      have hu0 := hl_ind 0 MeasurableSet.univ
      simp only [Set.indicator_univ] at hu0
      rw [← hu0, hZ0_eq]
      simp
    exact (hle0.trans_eq h0_eq).trans_lt ENNReal.one_lt_top
  refine ⟨supermartingale_of_setIntegral_succ_le hZ_adp hZ_int fun n s hs ↦ ?_,
    hZ_nn, by change ∫ ω, Z 0 ω ∂P ≤ 1; rw [hZ0_eq]; simp⟩
  have hsm : MeasurableSet[mΩ] s := ℱ.le n s hs
  have hnn_ind (m : ℕ) : 0 ≤ᵐ[P] s.indicator (Z m) :=
    Eventually.of_forall fun ω ↦ Set.indicator_nonneg (fun x _ ↦ tsum_nonneg fun k ↦ hF_nn k m x) ω
  rw [← integral_indicator hsm, ← integral_indicator hsm,
    ← ENNReal.ofReal_le_ofReal_iff (integral_nonneg_of_ae (hnn_ind n)),
    ofReal_integral_eq_lintegral_ofReal ((hZ_int (n + 1)).indicator hsm) (hnn_ind (n + 1)),
    ofReal_integral_eq_lintegral_ofReal ((hZ_int n).indicator hsm) (hnn_ind n),
    hl_ind (n + 1) hsm, hl_ind n hsm]
  refine tsum_le_tsum fun k ↦ ?_
  have hF_ind_nn (m : ℕ) : 0 ≤ᵐ[P] s.indicator (F k m) :=
    Eventually.of_forall fun ω ↦ Set.indicator_nonneg (fun x _ ↦ hF_nn k m x) ω
  rw [← ofReal_integral_eq_lintegral_ofReal (((hF_sm k).integrable (n + 1)).indicator hsm)
      (hF_ind_nn (n + 1)),
    ← ofReal_integral_eq_lintegral_ofReal (((hF_sm k).integrable n).indicator hsm)
      (hF_ind_nn n),
    integral_indicator hsm, integral_indicator hsm]
  exact ENNReal.ofReal_le_ofReal ((hF_sm k).setIntegral_le n.le_succ hs)

/-- **Test-supermartingale property of `kaufmannKoolenMixtureProcess`**: under mutually independent
observations `X` whose shifted increments `X i - μ` (`i ≥ 1`) are `σ ^ 2`-sub-Gaussian, the
mixture process `kaufmannKoolenMixtureProcess σ μ x X` is a test supermartingale with respect to the
prefix filtration generated by `fun i ω ↦ X (i + 1) ω - μ`. -/
theorem isTestSupermartingale_kaufmannKoolenMixtureProcess
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (σ μ x : ℝ) {X : ℕ → Ω → ℝ}
    (hX_meas : ∀ i, Measurable (fun ω ↦ X (i + 1) ω - μ))
    (hindep : iIndepFun X P)
    (hsubG : ∀ i, 1 ≤ i → HasSubgaussianMGF (fun ω ↦ X i ω - μ) (Real.toNNReal (σ ^ 2)) P) :
    IsTestSupermartingale (kaufmannKoolenMixtureProcess σ μ x X)
      (prefixFiltration (fun i ω ↦ X (i + 1) ω - μ) hX_meas) P := by
  let Y : ℕ → Ω → ℝ := fun i ω ↦ X (i + 1) ω - μ
  have hY_indep : iIndepFun Y P :=
    (hindep.precomp Nat.succ_injective).comp (fun _ u ↦ u - μ) (fun _ ↦ measurable_id.sub_const μ)
  have hY_subG : ∀ k, HasSubgaussianMGF (Y k) (Real.toNNReal (σ ^ 2)) P :=
    fun k ↦ hsubG (k + 1) (Nat.succ_pos k)
  let F : ℕ → ℕ → Ω → ℝ := fun k n ω ↦ sliceWeight k *
    (subgaussianExpProcess Y (σ ^ 2) (sliceTilt σ x k) n ω +
      subgaussianExpProcess Y (σ ^ 2) (-sliceTilt σ x k) n ω)
  refine isTestSupermartingale_tsum
    (ℱ := prefixFiltration (fun i ω ↦ X (i + 1) ω - μ) hX_meas) (P := P) (F := F)
    (fun k ↦ ?_) (fun k n ω ↦ ?_)
    (fun n ω ↦ summable_kaufmannKoolenMixture_term σ μ x X n ω) (fun ω ↦ ?_)
  · have hpos := (isTestSupermartingale_subgaussianExpProcess_of_iIndepFun
      hX_meas hY_indep hY_subG (sliceTilt σ x k)).supermartingale
    have hneg := (isTestSupermartingale_subgaussianExpProcess_of_iIndepFun
      hX_meas hY_indep hY_subG (-sliceTilt σ x k)).supermartingale
    exact (hpos.add hneg).smul_nonneg (sliceWeight_nonneg k)
  · exact mul_nonneg (sliceWeight_nonneg k)
      (add_nonneg (subgaussianExpProcess_nonneg _ _ _ _ _)
        (subgaussianExpProcess_nonneg _ _ _ _ _))
  · simp only [F, subgaussianExpProcess_zero, Pi.one_apply]
    have h : (fun k : ℕ ↦ sliceWeight k * ((1 : ℝ) + 1)) = fun k : ℕ ↦ 2 * sliceWeight k := by
      ext k; ring
    rw [h]
    exact hasSum_two_mul_sliceWeight

/-- **Kaufmann–Koolen mixture supermartingale inclusion**: for any `0 < σ`, `μ : ℝ`, and `0 < x`,
there exists a nonnegative mixture supermartingale `Z : ℕ → Ω → ℝ` with `Z 0 = 1` such that
`{ω | x ≤ mixProcess σ μ X n ω - kaufmannKoolenConst} ⊆ {ω | Real.exp (4 * x / 5) ≤ Z n ω}` for all
`1 ≤ n`. -/
theorem exists_mixture_supermartingale_inclusion
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {σ : ℝ} (hσ : 0 < σ) (μ : ℝ) {x : ℝ} (hx : 0 < x) {X : ℕ → Ω → ℝ}
    (hX_meas : ∀ i, Measurable (fun ω ↦ X (i + 1) ω - μ))
    (hindep : iIndepFun X P)
    (hsubG : ∀ i, 1 ≤ i → HasSubgaussianMGF (fun ω ↦ X i ω - μ) (Real.toNNReal (σ ^ 2)) P) :
    ∃ Z : ℕ → Ω → ℝ,
      IsTestSupermartingale Z (prefixFiltration (fun i ω ↦ X (i + 1) ω - μ) hX_meas) P ∧
      (∀ ω, Z 0 ω = 1) ∧
      (∀ n ω, 0 ≤ Z n ω) ∧
      ∀ n : ℕ, 1 ≤ n →
        {ω | x ≤ mixProcess σ μ X n ω - kaufmannKoolenConst} ⊆
          {ω | Real.exp (4 * x / 5) ≤ Z n ω} :=
  ⟨kaufmannKoolenMixtureProcess σ μ x X,
    isTestSupermartingale_kaufmannKoolenMixtureProcess σ μ x hX_meas hindep hsubG,
    kaufmannKoolenMixtureProcess_zero σ μ x X,
    kaufmannKoolenMixtureProcess_nonneg σ μ x X,
    fun _ hn1 ↦ mixProcess_ge_subset_kaufmannKoolenMixtureProcess hσ μ hx X hn1⟩

/-- **Time-uniform exponential boundary crossing for `mixProcess`**: for any mutually independent
sequence `X` with `σ ^ 2`-sub-Gaussian increments `X i - μ` (`i ≥ 1`) and any `0 < x`,
`P.real {ω | ∃ n : ℕ, 1 ≤ n ∧ x ≤ mixProcess σ μ X n ω - kaufmannKoolenConst} ≤
  Real.exp (-(4 * x / 5))`. -/
theorem measureReal_exists_mixProcess_sub_const_ge_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {σ μ x : ℝ} (hσ : 0 < σ) (hx : 0 < x) {X : ℕ → Ω → ℝ}
    (hindep : iIndepFun X P)
    (hsubG : ∀ i, 1 ≤ i → HasSubgaussianMGF (fun ω ↦ X i ω - μ) (Real.toNNReal (σ ^ 2)) P) :
    P.real {ω | ∃ n : ℕ, 1 ≤ n ∧ x ≤ mixProcess σ μ X n ω - kaufmannKoolenConst} ≤
      Real.exp (-(4 * x / 5)) := by
  let φ : ℕ → ℝ → ℝ := fun i u ↦ if 1 ≤ i then u - μ else 0
  have hφ_meas (i : ℕ) : Measurable (φ i) := by
    dsimp only [φ]
    split_ifs
    · exact measurable_id.sub_const μ
    · exact measurable_const
  let Y : ℕ → Ω → ℝ := fun i ω ↦ φ i (X i ω)
  have hY_indep : iIndepFun Y P := hindep.comp φ hφ_meas
  have hY_aem (i : ℕ) : AEMeasurable (Y i) P := by
    dsimp only [Y, φ]
    split_ifs with hi
    · exact (hsubG i hi).aemeasurable
    · exact aemeasurable_const
  let Y' : ℕ → Ω → ℝ := fun i ↦ (hY_aem i).mk (Y i)
  have hY'_indep : iIndepFun Y' P := hY_indep.congr fun i ↦ (hY_aem i).ae_eq_mk
  let X' : ℕ → Ω → ℝ := fun i ω ↦ Y' i ω + μ
  have hX'_indep : iIndepFun X' P :=
    hY'_indep.comp (fun _ u ↦ u + μ) (fun _ ↦ measurable_id.add_const μ)
  have hX'_meas (i : ℕ) : Measurable (fun ω ↦ X' (i + 1) ω - μ) := by
    have h1 : (fun ω ↦ X' (i + 1) ω - μ) = Y' (i + 1) := by ext ω; simp [X']
    rw [h1]
    exact (hY_aem (i + 1)).measurable_mk
  have hX'_ae (i : ℕ) (hi : 1 ≤ i) : (fun ω ↦ X i ω - μ) =ᵐ[P] (fun ω ↦ X' i ω - μ) := by
    have hY_eq : Y i = fun ω ↦ X i ω - μ := by ext ω; simp [Y, φ, hi]
    have hX'_eq : (fun ω ↦ X' i ω - μ) = Y' i := by ext ω; simp [X']
    rw [← hY_eq, hX'_eq]
    exact (hY_aem i).ae_eq_mk
  have hX'_subG (i : ℕ) (hi : 1 ≤ i) :
      HasSubgaussianMGF (fun ω ↦ X' i ω - μ) (Real.toNNReal (σ ^ 2)) P :=
    (hsubG i hi).congr (hX'_ae i hi)
  have htsm := isTestSupermartingale_kaufmannKoolenMixtureProcess σ μ x hX'_meas hX'_indep hX'_subG
  have hville := htsm.supermartingale.measureReal_exists_ge_le_div htsm.ae_nonneg
    (Real.exp_pos (4 * x / 5))
  have hinit : ∫ ω, kaufmannKoolenMixtureProcess σ μ x X' 0 ω ∂P = 1 := by
    simp
  rw [hinit, one_div, ← Real.exp_neg] at hville
  have hsub' : {ω | ∃ n : ℕ, 1 ≤ n ∧ x ≤ mixProcess σ μ X' n ω - kaufmannKoolenConst} ⊆
      {ω | ∃ n : ℕ, Real.exp (4 * x / 5) ≤ kaufmannKoolenMixtureProcess σ μ x X' n ω} := by
    rintro ω ⟨n, hn1, hω⟩
    exact ⟨n, mixProcess_ge_subset_kaufmannKoolenMixtureProcess hσ μ hx X' hn1 hω⟩
  have hcongr :
      ({ω | ∃ n : ℕ, 1 ≤ n ∧ x ≤ mixProcess σ μ X n ω - kaufmannKoolenConst} : Set Ω) =ᵐ[P]
      {ω | ∃ n : ℕ, 1 ≤ n ∧ x ≤ mixProcess σ μ X' n ω - kaufmannKoolenConst} := by
    have hall : ∀ᵐ ω ∂P, ∀ i : ℕ, 1 ≤ i → X i ω = X' i ω := by
      rw [ae_all_iff]
      intro i
      by_cases hi : 1 ≤ i
      · filter_upwards [hX'_ae i hi] with ω hω _ using by linarith
      · exact Eventually.of_forall fun _ h ↦ (hi h).elim
    filter_upwards [hall] with ω hω
    refine exists_congr fun n ↦ and_congr_right fun _ ↦ ?_
    have hmean : empiricalMean X 1 n ω = empiricalMean X' 1 n ω := by
      simp only [empiricalMean_def]
      congr 1
      refine Finset.sum_congr rfl fun i hi ↦ hω i (Finset.mem_Icc.mp hi).1
    simp [mixProcess_def, hmean]
  rw [measureReal_congr hcongr]
  exact (measureReal_mono hsub' (measure_ne_top P _)).trans hville

/-- **Time-uniform concentration inequality for `mixProcess`**: for any probability space
`(Ω, P)`, `0 < σ`, `μ : ℝ`, `δ ∈ (0, 1)`, and mutually independent sequence `X : ℕ → Ω → ℝ` whose
centered observations `X i - μ` (`i ≥ 1`) are `σ ^ 2`-sub-Gaussian,
`P.real {ω | ∃ n : ℕ, 1 ≤ n ∧ (5 / 4) * log (1 / δ) + 11 / 2 < mixProcess σ μ X n ω} ≤ δ`. -/
theorem measureReal_exists_mixProcess_gt_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {σ μ δ : ℝ} (hσ : 0 < σ) (hδ0 : 0 < δ) (hδ1 : δ < 1) {X : ℕ → Ω → ℝ}
    (hindep : iIndepFun X P)
    (hsubG : ∀ i, 1 ≤ i → HasSubgaussianMGF (fun ω ↦ X i ω - μ) (Real.toNNReal (σ ^ 2)) P) :
    P.real {ω | ∃ n : ℕ, 1 ≤ n ∧ (5 / 4 : ℝ) * Real.log (1 / δ) + 11 / 2 < mixProcess σ μ X n ω} ≤
      δ := by
  let x : ℝ := (5 / 4 : ℝ) * Real.log (1 / δ)
  have hx : 0 < x := by
    dsimp only [x]
    have h1δ : 1 < 1 / δ := one_lt_one_div hδ0 hδ1
    exact mul_pos (by norm_num) (Real.log_pos h1δ)
  have hsub :
      {ω | ∃ n : ℕ, 1 ≤ n ∧ (5 / 4 : ℝ) * Real.log (1 / δ) + 11 / 2 < mixProcess σ μ X n ω} ⊆
        {ω | ∃ n : ℕ, 1 ≤ n ∧ x ≤ mixProcess σ μ X n ω - kaufmannKoolenConst} := by
    rintro ω ⟨n, hn1, hω⟩
    refine ⟨n, hn1, ?_⟩
    have hc := kaufmannKoolenConst_le
    dsimp only [x]
    linarith
  have hexp : Real.exp (-(4 * x / 5)) = δ := by
    dsimp only [x]
    have h1 : -(4 * ((5 / 4 : ℝ) * Real.log (1 / δ)) / 5) = -Real.log (1 / δ) := by ring
    rw [h1, Real.exp_neg, Real.exp_log (one_div_pos.mpr hδ0), one_div, inv_inv]
  exact (measureReal_mono hsub (measure_ne_top P _)).trans
    ((measureReal_exists_mixProcess_sub_const_ge_le hσ hx hindep hsubG).trans_eq hexp)

/-- Shifted-index time-uniform concentration inequality for `mixProcess`: for any shift `k : ℕ`,
applying the time-uniform concentration bound to the shifted sequence `fun r ω ↦ X (k + r) ω`
bounds the probability that
`r * D(μ̂_{k+1:k+r}; μ) - 3 * log (1 + log r) > (5 / 4) * log (1 / δ) + 11 / 2` for some `r ≥ 1`. -/
theorem measureReal_exists_shifted_mixProcess_gt_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {σ μ δ : ℝ} (hσ : 0 < σ) (hδ0 : 0 < δ) (hδ1 : δ < 1) (k : ℕ) {X : ℕ → Ω → ℝ}
    (hindep : iIndepFun X P)
    (hsubG : ∀ i, k + 1 ≤ i → HasSubgaussianMGF (fun ω ↦ X i ω - μ) (Real.toNNReal (σ ^ 2)) P) :
    P.real {ω | ∃ r : ℕ, 1 ≤ r ∧
      (5 / 4 : ℝ) * Real.log (1 / δ) + 11 / 2 <
        (r : ℝ) * gaussianKL σ (empiricalMean X (k + 1) (k + r) ω) μ -
          3 * Real.log (1 + Real.log (r : ℝ))} ≤ δ := by
  let Y : ℕ → Ω → ℝ := fun r ω ↦ X (k + r) ω
  have hY_indep : iIndepFun Y P :=
    hindep.precomp (fun _ _ h ↦ Nat.add_left_cancel h)
  have hY_subG : ∀ r, 1 ≤ r → HasSubgaussianMGF (fun ω ↦ Y r ω - μ) (Real.toNNReal (σ ^ 2)) P :=
    fun r hr ↦ hsubG (k + r) (Nat.add_le_add_left hr k)
  have hmean (r : ℕ) (ω : Ω) : empiricalMean X (k + 1) (k + r) ω = empiricalMean Y 1 r ω := by
    simp only [empiricalMean_def, Y]
    have hsub : k + r + 1 - (k + 1) = r + 1 - 1 := by omega
    rw [hsub]
    congr 1
    refine (Finset.sum_bij (fun i _ ↦ k + i) ?_ ?_ ?_ ?_).symm
    · intro i hi; rw [Finset.mem_Icc] at hi ⊢; omega
    · intro i₁ _ i₂ _ h; omega
    · intro j hj; rw [Finset.mem_Icc] at hj
      exact ⟨j - k, Finset.mem_Icc.mpr (by omega), by omega⟩
    · intro _ _; rfl
  simpa only [hmean, ← mixProcess_def] using
    measureReal_exists_mixProcess_gt_le hσ hδ0 hδ1 hY_indep hY_subG

/-! ### Two-sample sub-Gaussian empirical-mean difference concentration -/

/-- **Two-sample sub-Gaussian concentration inequality (non-strict tail event)**: for mutually
independent observations `X` whose pre-change sample `X_1, …, X_s` (`1 ≤ s`) is `σ ^ 2`-sub-Gaussian
around `μ₀` and whose post-change sample `X_{s+1}, …, X_{s+r}` (`1 ≤ r`) is `σ ^ 2`-sub-Gaussian
around `μ₁`, and any `u : ℝ`,
`P.real {ω | u ≤ (s * r / (s + r)) * ((μ̂_{1:s} - μ̂_{s+1:s+r}) - (μ₀ - μ₁)) ^ 2} ≤
  2 * Real.exp (-u / (2 * σ ^ 2))`. -/
theorem measureReal_twoSample_subGaussian_diff_ge_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {σ μ₀ μ₁ : ℝ} (hσ : 0 < σ) (u : ℝ) {s r : ℕ} (hs : 1 ≤ s) (hr : 1 ≤ r)
    {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hsubG₀ : ∀ i ∈ Finset.Icc 1 s,
      HasSubgaussianMGF (fun ω ↦ X i ω - μ₀) (Real.toNNReal (σ ^ 2)) P)
    (hsubG₁ : ∀ i ∈ Finset.Icc (s + 1) (s + r),
      HasSubgaussianMGF (fun ω ↦ X i ω - μ₁) (Real.toNNReal (σ ^ 2)) P) :
    P.real {ω | u ≤ ((s : ℝ) * (r : ℝ) / ((s : ℝ) + (r : ℝ))) *
      ((empiricalMean X 1 s ω - empiricalMean X (s + 1) (s + r) ω) - (μ₀ - μ₁)) ^ 2} ≤
      2 * Real.exp (-u / (2 * σ ^ 2)) := by
  rcases lt_or_ge u 0 with hu_neg | hu
  · have hexp_ge : 1 ≤ Real.exp (-u / (2 * σ ^ 2)) :=
      Real.one_le_exp (div_nonneg (by linarith) (by positivity))
    have hp_le : P.real {ω | u ≤ ((s : ℝ) * (r : ℝ) / ((s : ℝ) + (r : ℝ))) *
        ((empiricalMean X 1 s ω - empiricalMean X (s + 1) (s + r) ω) - (μ₀ - μ₁)) ^ 2} ≤ 1 :=
      (measureReal_mono (Set.subset_univ _) (measure_ne_top P _)).trans_eq probReal_univ
    linarith
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  let g : ℕ → ℝ → ℝ := fun i x ↦
    if i ≤ s then (1 / (s : ℝ)) * (x - μ₀) else (-1 / (r : ℝ)) * (x - μ₁)
  let Z : ℕ → Ω → ℝ := fun i ω ↦ g i (X i ω)
  have hg_meas (i : ℕ) : Measurable (g i) := by
    dsimp only [g]
    split_ifs
    · exact (measurable_id.sub_const μ₀).const_mul _
    · exact (measurable_id.sub_const μ₁).const_mul _
  have hZ_indep : iIndepFun Z P := hindep.comp g hg_meas
  let c₀ : ℝ≥0 := ⟨(1 / (s : ℝ)) ^ 2, sq_nonneg _⟩ * Real.toNNReal (σ ^ 2)
  let c₁ : ℝ≥0 := ⟨(-1 / (r : ℝ)) ^ 2, sq_nonneg _⟩ * Real.toNNReal (σ ^ 2)
  let c : ℕ → ℝ≥0 := fun i ↦ if i ≤ s then c₀ else c₁
  have hZ_subG : ∀ i ∈ Finset.Icc 1 (s + r), HasSubgaussianMGF (Z i) (c i) P := by
    intro i hi
    rw [Finset.mem_Icc] at hi
    dsimp only [Z, g, c]
    split_ifs with his
    · exact (hsubG₀ i (Finset.mem_Icc.mpr ⟨hi.1, his⟩)).const_mul (1 / (s : ℝ))
    · exact (hsubG₁ i (Finset.mem_Icc.mpr ⟨by omega, hi.2⟩)).const_mul (-1 / (r : ℝ))
  let D : Ω → ℝ := fun ω ↦ ∑ i ∈ Finset.Icc 1 (s + r), Z i ω
  let C : ℝ≥0 := ∑ i ∈ Finset.Icc 1 (s + r), c i
  have hD_subG : HasSubgaussianMGF D C P :=
    HasSubgaussianMGF.sum_of_iIndepFun hZ_indep hZ_subG
  have hD_eq (ω : Ω) :
      D ω = (empiricalMean X 1 s ω - empiricalMean X (s + 1) (s + r) ω) - (μ₀ - μ₁) := by
    dsimp only [D]
    rw [sum_Icc_one_split (fun i ↦ Z i ω) hs (Nat.le_add_right s r)]
    have hsum₀ : ∑ i ∈ Finset.Icc 1 s, Z i ω = empiricalMean X 1 s ω - μ₀ := by
      have hcongr : ∑ i ∈ Finset.Icc 1 s, Z i ω =
          ∑ i ∈ Finset.Icc 1 s, (1 / (s : ℝ)) * (X i ω - μ₀) := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have his : i ≤ s := (Finset.mem_Icc.mp hi).2
        simp [Z, g, his]
      rw [hcongr, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc,
        Nat.add_sub_cancel, nsmul_eq_mul, ← mul_empiricalMean_one_eq_sum X s ω]
      have hs_ne : (s : ℝ) ≠ 0 := hs_pos.ne'
      field_simp
    have hsum₁ : ∑ i ∈ Finset.Icc (s + 1) (s + r), Z i ω =
        -(empiricalMean X (s + 1) (s + r) ω - μ₁) := by
      have hcongr : ∑ i ∈ Finset.Icc (s + 1) (s + r), Z i ω =
          ∑ i ∈ Finset.Icc (s + 1) (s + r), (-1 / (r : ℝ)) * (X i ω - μ₁) := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have his : ¬ (i ≤ s) := by have := (Finset.mem_Icc.mp hi).1; omega
        simp [Z, g, his]
      have hcard : s + r + 1 - (s + 1) = r := by omega
      have hsub : s + r - s = r := Nat.add_sub_cancel_left s r
      have hmean₁ := mul_empiricalMean_succ_eq_sum X s (s + r) ω
      rw [hsub] at hmean₁
      rw [hcongr, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc,
        hcard, nsmul_eq_mul, ← hmean₁]
      have hr_ne : (r : ℝ) ≠ 0 := hr_pos.ne'
      field_simp
    rw [hsum₀, hsum₁]
    ring
  have hC_val : (C : ℝ) = σ ^ 2 * (((s : ℝ) + (r : ℝ)) / ((s : ℝ) * (r : ℝ))) := by
    have hsplit : (C : ℝ) = (∑ i ∈ Finset.Icc 1 s, (c i : ℝ)) +
        ∑ i ∈ Finset.Icc (s + 1) (s + r), (c i : ℝ) := by
      dsimp only [C]
      push_cast
      exact sum_Icc_one_split (fun i ↦ (c i : ℝ)) hs (Nat.le_add_right s r)
    have hc₀_val : (c₀ : ℝ) = (1 / (s : ℝ)) ^ 2 * σ ^ 2 := by
      rw [show c₀ = NNReal.mk ((1 / (s : ℝ)) ^ 2) (sq_nonneg _) * Real.toNNReal (σ ^ 2) from rfl,
        NNReal.coe_mul, NNReal.coe_mk, Real.coe_toNNReal (σ ^ 2) (sq_nonneg σ)]
    have hc₁_val : (c₁ : ℝ) = (-1 / (r : ℝ)) ^ 2 * σ ^ 2 := by
      rw [show c₁ = NNReal.mk ((-1 / (r : ℝ)) ^ 2) (sq_nonneg _) * Real.toNNReal (σ ^ 2) from rfl,
        NNReal.coe_mul, NNReal.coe_mk, Real.coe_toNNReal (σ ^ 2) (sq_nonneg σ)]
    have hc₀ : ∑ i ∈ Finset.Icc 1 s, (c i : ℝ) = (s : ℝ) * ((1 / (s : ℝ)) ^ 2 * σ ^ 2) := by
      have hcongr : ∑ i ∈ Finset.Icc 1 s, (c i : ℝ) =
          ∑ _i ∈ Finset.Icc 1 s, ((1 / (s : ℝ)) ^ 2 * σ ^ 2) := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have his : i ≤ s := (Finset.mem_Icc.mp hi).2
        simp only [c, his, ↓reduceIte, hc₀_val]
      rw [hcongr, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
    have hc₁ : ∑ i ∈ Finset.Icc (s + 1) (s + r), (c i : ℝ) =
        (r : ℝ) * ((-1 / (r : ℝ)) ^ 2 * σ ^ 2) := by
      have hcongr : ∑ i ∈ Finset.Icc (s + 1) (s + r), (c i : ℝ) =
          ∑ _i ∈ Finset.Icc (s + 1) (s + r), ((-1 / (r : ℝ)) ^ 2 * σ ^ 2) := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have his : ¬ (i ≤ s) := by have := (Finset.mem_Icc.mp hi).1; omega
        simp only [c, his, ↓reduceIte, hc₁_val]
      have hcard : s + r + 1 - (s + 1) = r := by omega
      rw [hcongr, Finset.sum_const, Nat.card_Icc, hcard, nsmul_eq_mul]
    rw [hsplit, hc₀, hc₁]
    have hs_ne : (s : ℝ) ≠ 0 := hs_pos.ne'
    have hr_ne : (r : ℝ) ≠ 0 := hr_pos.ne'
    field_simp
    ring
  let ε : ℝ := Real.sqrt (u * (((s : ℝ) + (r : ℝ)) / ((s : ℝ) * (r : ℝ))))
  have hε_nn : 0 ≤ ε := Real.sqrt_nonneg _
  have hsub : {ω | u ≤ ((s : ℝ) * (r : ℝ) / ((s : ℝ) + (r : ℝ))) *
      ((empiricalMean X 1 s ω - empiricalMean X (s + 1) (s + r) ω) - (μ₀ - μ₁)) ^ 2} ⊆
      {ω | ε ≤ D ω} ∪ {ω | ε ≤ (-D) ω} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_union, Pi.neg_apply, ← hD_eq ω] at hω ⊢
    have hε_sq : ε ^ 2 ≤ (D ω) ^ 2 := by
      dsimp only [ε]
      rw [Real.sq_sqrt (by positivity)]
      have hratio_pos : 0 < ((s : ℝ) + (r : ℝ)) / ((s : ℝ) * (r : ℝ)) := by positivity
      have hmul := mul_le_mul_of_nonneg_right hω hratio_pos.le
      have hcancel : (((s : ℝ) * (r : ℝ) / ((s : ℝ) + (r : ℝ))) * (D ω) ^ 2) *
          (((s : ℝ) + (r : ℝ)) / ((s : ℝ) * (r : ℝ))) = (D ω) ^ 2 := by
        have h1 : (s : ℝ) + (r : ℝ) ≠ 0 := by positivity
        have h2 : (s : ℝ) * (r : ℝ) ≠ 0 := by positivity
        field_simp
      rwa [hcancel] at hmul
    have habs : ε ≤ |D ω| := by
      rw [← Real.sqrt_sq hε_nn, ← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt hε_sq
    rcases le_total 0 (D ω) with hD0 | hD0
    · left; rwa [abs_of_nonneg hD0] at habs
    · right; rwa [abs_of_nonpos hD0] at habs
  have htail₁ := hD_subG.measure_ge_le hε_nn
  have htail₂ := hD_subG.neg.measure_ge_le hε_nn
  have hexp_eq : Real.exp (-ε ^ 2 / (2 * (C : ℝ))) = Real.exp (-u / (2 * σ ^ 2)) := by
    congr 1
    dsimp only [ε]
    rw [Real.sq_sqrt (by positivity), hC_val]
    have h1 : (s : ℝ) + (r : ℝ) ≠ 0 := by positivity
    have h2 : (s : ℝ) * (r : ℝ) ≠ 0 := by positivity
    have h3 : σ ^ 2 ≠ 0 := (sq_pos_of_pos hσ).ne'
    field_simp
  rw [hexp_eq] at htail₁ htail₂
  calc P.real {ω | u ≤ ((s : ℝ) * (r : ℝ) / ((s : ℝ) + (r : ℝ))) *
        ((empiricalMean X 1 s ω - empiricalMean X (s + 1) (s + r) ω) - (μ₀ - μ₁)) ^ 2}
      ≤ P.real ({ω | ε ≤ D ω} ∪ {ω | ε ≤ (-D) ω}) :=
        measureReal_mono hsub (measure_ne_top P _)
    _ ≤ P.real {ω | ε ≤ D ω} + P.real {ω | ε ≤ (-D) ω} :=
        measureReal_union_le _ _
    _ ≤ Real.exp (-u / (2 * σ ^ 2)) + Real.exp (-u / (2 * σ ^ 2)) :=
        add_le_add htail₁ htail₂
    _ = 2 * Real.exp (-u / (2 * σ ^ 2)) := by ring

/-- **Two-sample sub-Gaussian concentration inequality (strict tail event)**: for mutually
independent observations `X` whose pre-change sample `X_1, …, X_s` (`1 ≤ s`) is `σ ^ 2`-sub-Gaussian
around `μ₀` and whose post-change sample `X_{s+1}, …, X_{s+r}` (`1 ≤ r`) is `σ ^ 2`-sub-Gaussian
around `μ₁`, and any `u : ℝ`,
`P.real {ω | u < (s * r / (s + r)) * ((μ̂_{1:s} - μ̂_{s+1:s+r}) - (μ₀ - μ₁)) ^ 2} ≤
  2 * Real.exp (-u / (2 * σ ^ 2))`. -/
theorem measureReal_twoSample_subGaussian_diff_gt_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {σ μ₀ μ₁ : ℝ} (hσ : 0 < σ) (u : ℝ) {s r : ℕ} (hs : 1 ≤ s) (hr : 1 ≤ r)
    {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hsubG₀ : ∀ i ∈ Finset.Icc 1 s,
      HasSubgaussianMGF (fun ω ↦ X i ω - μ₀) (Real.toNNReal (σ ^ 2)) P)
    (hsubG₁ : ∀ i ∈ Finset.Icc (s + 1) (s + r),
      HasSubgaussianMGF (fun ω ↦ X i ω - μ₁) (Real.toNNReal (σ ^ 2)) P) :
    P.real {ω | u < ((s : ℝ) * (r : ℝ) / ((s : ℝ) + (r : ℝ))) *
      ((empiricalMean X 1 s ω - empiricalMean X (s + 1) (s + r) ω) - (μ₀ - μ₁)) ^ 2} ≤
      2 * Real.exp (-u / (2 * σ ^ 2)) := by
  refine (measureReal_mono ?_ (measure_ne_top P _)).trans
    (measureReal_twoSample_subGaussian_diff_ge_le hσ u hs hr hindep hsubG₀ hsubG₁)
  intro ω hω
  simp only [Set.mem_ofPred_eq] at hω ⊢
  exact le_of_lt hω

end Papers.arxiv_2511_12803
