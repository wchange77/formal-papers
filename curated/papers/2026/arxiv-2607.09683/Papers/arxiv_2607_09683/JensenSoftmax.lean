module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paolo D'Alberto, Ashish Siarasao, Elliott
   Delaye, Rajeev Patwari, "Ablation, Statistical Inference, and Validation for KV-Cache
   Compression", arXiv:2607.09683 (v1), https://arxiv.org/abs/2607.09683v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.GibbsMeasuresAs.LogSumExp
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Jensen Amplification Through Softmax vs. V-Path Linearity

This module formalizes the mathematical mechanism behind the K-path vs. V-path asymmetry studied in
the statistical validation section of *Ablation, Statistical Inference, and Validation for KV-Cache
Compression* (`arXiv:2607.09683v1`).

Specifically, random score corrections added to attention logits $s + \varepsilon$ pass through
the convex exponential weights $\exp(s + \varepsilon)$, where zero-mean perturbations amplify
expected unnormalized weights via Jensen's inequality (with exact amplification factor
$\exp(\sigma^2 / 2)$ for Gaussian perturbations $\varepsilon \sim \mathcal{N}(0, \sigma^2)$) and
amplify heterogeneous residual variance inversely in the number of projections $m$. By contrast,
value-cache perturbations enter the attention output $T_j = \sum_i a_i V_{ij}$ linearly through a
weighted sum over tokens, incurring zero Jensen amplification.

## Main declarations

- **Exponential and log-sum-exp convexity vs. normalized softmax non-convexity**:
  `Papers.arxiv_2607_09683.strictConvexOn_exp_univ`,
  `Papers.arxiv_2607_09683.convexOn_exp_univ`,
  `Papers.arxiv_2607_09683.convexOn_logSumExp_univ`,
  `Papers.arxiv_2607_09683.softmax_fin2_slice_eq_inv`,
  `Papers.arxiv_2607_09683.strictConcaveOn_softmax_fin2_Ici`,
  `Papers.arxiv_2607_09683.strictConvexOn_softmax_fin2_Iic`,
  `Papers.arxiv_2607_09683.softmax_midpoint_zero_four`,
  `Papers.arxiv_2607_09683.softmax_midpoint_neg_four_zero`,
  `Papers.arxiv_2607_09683.not_convexOn_softmax_univ`,
  `Papers.arxiv_2607_09683.not_concaveOn_softmax_univ`.
- **Exact Gaussian score-noise MGF identity and $1/m$ scaling**:
  `Papers.arxiv_2607_09683.integrable_exp_add_gaussianReal`,
  `Papers.arxiv_2607_09683.integrable_exp_add_of_hasLaw_gaussianReal`,
  `Papers.arxiv_2607_09683.integral_exp_add_gaussianReal`,
  `Papers.arxiv_2607_09683.integral_exp_add_of_hasLaw_gaussianReal`,
  `Papers.arxiv_2607_09683.strictMono_exp_half_sq`,
  `Papers.arxiv_2607_09683.strictMonoOn_exp_half_sq`,
  `Papers.arxiv_2607_09683.exp_lt_integral_exp_add_gaussianReal`,
  `Papers.arxiv_2607_09683.exp_lt_integral_exp_add_of_hasLaw_gaussianReal`,
  `Papers.arxiv_2607_09683.exp_half_div_lt_of_lt`,
  `Papers.arxiv_2607_09683.amp_factor_lt_of_inv_proj_lt`,
  `Papers.arxiv_2607_09683.integral_exp_add_lt_of_inv_proj_lt`.
- **General zero-mean Jensen amplification and heterogeneous residual bias**:
  `Papers.arxiv_2607_09683.exp_le_integral_exp_add_of_zero_mean`,
  `Papers.arxiv_2607_09683.exp_lt_integral_exp_add_of_nonconst`,
  `Papers.arxiv_2607_09683.integral_exp_add_lt_of_eq_score_of_std_lt`,
  `Papers.arxiv_2607_09683.integral_exp_add_div_eq_of_eq_score`,
  `Papers.arxiv_2607_09683.one_lt_integral_exp_add_div_of_eq_score`,
  `Papers.arxiv_2607_09683.integral_exp_add_lt_of_residual_norm_lt`.
- **V-path linearity (zero Jensen bias)**:
  `Papers.arxiv_2607_09683.integral_vPath_eq_sum`,
  `Papers.arxiv_2607_09683.integral_vPath_add_zero_mean`,
  `Papers.arxiv_2607_09683.integral_vPath_of_simplex_add_const`,
  `Papers.arxiv_2607_09683.integral_vPath_softmax_eq_sum`.
- **Joint intended-domain witnesses**:
  `Papers.arxiv_2607_09683.jensenSoftmax_gaussian_witness`,
  `Papers.arxiv_2607_09683.jensenSoftmax_heterogeneous_witness`,
  `Papers.arxiv_2607_09683.vPath_linear_witness`.

## Source correspondence

Corresponds to `kvcache_compression_benchmark.tex`
(`arXiv:2607.09683v1`):
- Section 2 (Background, lines 188–192) and Section 4 (Results I: TQ Ablation,
  lines 367–374): linearity of $T_j = \sum_i a_i V_{ij}$ in $V$ versus score-domain perturbations
  on the K-path.
- Section 5 (Results II: Statistical Validation, paragraph "Jensen's inequality", lines 435–444):
  $\mathbb{E}[\exp(s + \varepsilon)] = \exp(s) \cdot \exp(\sigma^2 / 2)$ for
  $\varepsilon \sim \mathcal{N}(0, \sigma^2)$ with $\sigma^2 \propto \|e\|^2 / m$, strict
  amplification through $\exp$, and zero Jensen amplification on V-path corrections.
- Section 5 (paragraph "$m$ controls the SQ gap", lines 446–450):
  $1/m$ variance scaling comparison as the projection count $m$ increases.

## Formalization Notes

- Section 5 (line 435 of `arXiv:2607.09683v1`) states: *"The softmax
  is convex in its argument: $\mathbb{E}[\exp(s + \varepsilon)] = \exp(s) \cdot
  \exp(\sigma^2/2)$."* While the unnormalized exponential numerator $\exp(\cdot)$ is strictly
  convex on $\mathbb{R}$ and the log-normalizer $\mathrm{logSumExp}$ is convex on $\mathbb{R}^S$,
  the normalized softmax coordinate map $z \mapsto \exp(z_0) / \sum_j \exp(z_j)$ is neither
  convex nor concave on $\mathbb{R}^S$ for $S \ge 2$ (`not_convexOn_softmax_univ`,
  `not_concaveOn_softmax_univ`): on `Fin 2 → ℝ`, the slice $x \mapsto \mathrm{softmax}(x, 0)_0 =
  (1 + e^{-x})^{-1}$ is strictly concave on $[0, \infty)$ (violating convexity at `![0, 0]` and
  `![4, 0]`) and strictly convex on $(-\infty, 0]$ (violating concavity at `![-4, 0]` and
  `![0, 0]`).
-/

public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace Papers.arxiv_2607_09683

/-! ### 1. Exponential and Log-Sum-Exp Convexity vs. Normalized Softmax Non-Convexity -/

section ConvexityAndSoftmaxCounterexample

/-- The exponential function `Real.exp` is strictly convex on `Set.univ`. -/
theorem strictConvexOn_exp_univ : StrictConvexOn ℝ Set.univ Real.exp :=
  strictConvexOn_exp

/-- The exponential function `Real.exp` is convex on `Set.univ`. -/
theorem convexOn_exp_univ : ConvexOn ℝ Set.univ Real.exp :=
  convexOn_exp

/-- On any nonempty finite set `s`, `Finset.logSumExp s` is convex on `Set.univ`. -/
theorem convexOn_logSumExp_univ {ι : Type*} {s : Finset ι} (hs : s.Nonempty) :
    ConvexOn ℝ Set.univ (Finset.logSumExp s) :=
  Finset.convexOn_univ_logSumExp hs

private lemma softmax_fin2_apply (x y : ℝ) (i : Fin 2) :
    Finset.softmax (Finset.univ : Finset (Fin 2)) ![x, y] i =
      Real.exp (![x, y] i) / (Real.exp x + Real.exp y) := by
  rw [Finset.softmax_apply, Fin.sum_univ_two]
  rfl

/-- Along the two-coordinate slice `x ↦ ![x, 0]`, coordinate `0` of normalized `Finset.softmax`
equals the logistic sigmoid `(1 + Real.exp (-x))⁻¹`. -/
theorem softmax_fin2_slice_eq_inv (x : ℝ) :
    Finset.softmax (Finset.univ : Finset (Fin 2)) ![x, 0] 0 = (1 + Real.exp (-x))⁻¹ := by
  rw [softmax_fin2_apply]
  simp only [Matrix.cons_val_zero, Real.exp_zero]
  have hx : Real.exp x * Real.exp (-x) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hden : Real.exp x + 1 ≠ 0 := by positivity
  have hden' : 1 + Real.exp (-x) ≠ 0 := by positivity
  rw [inv_eq_one_div, div_eq_div_iff hden hden']
  calc
    Real.exp x * (1 + Real.exp (-x)) = Real.exp x + Real.exp x * Real.exp (-x) := by ring
    _ = 1 * (Real.exp x + 1) := by rw [hx]; ring

private lemma hasDerivAt_logistic (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (1 + Real.exp (-t))⁻¹)
      (Real.exp (-x) / (1 + Real.exp (-x)) ^ 2) x := by
  have hpos : 1 + Real.exp (-x) ≠ 0 := by positivity
  have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (Real.exp (-x) * (-1)) x :=
    (Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)
  have hinner : HasDerivAt (fun t : ℝ ↦ 1 + Real.exp (-t)) (-Real.exp (-x)) x := by
    simpa only [mul_neg, mul_one] using hexp.const_add (1 : ℝ)
  convert hinner.inv hpos using 1
  ring

private lemma deriv_logistic (x : ℝ) :
    deriv (fun t : ℝ ↦ (1 + Real.exp (-t))⁻¹) x =
      Real.exp (-x) / (1 + Real.exp (-x)) ^ 2 :=
  (hasDerivAt_logistic x).deriv

private lemma hasDerivAt_deriv_logistic (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.exp (-t) / (1 + Real.exp (-t)) ^ 2)
      (Real.exp (-x) * (Real.exp (-x) - 1) / (1 + Real.exp (-x)) ^ 3) x := by
  have hden_ne : 1 + Real.exp (-x) ≠ 0 := by positivity
  have hden_sq_ne : (1 + Real.exp (-x)) ^ 2 ≠ 0 := pow_ne_zero 2 hden_ne
  have hnum : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-Real.exp (-x)) x := by
    have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (Real.exp (-x) * (-1)) x :=
      (Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)
    simpa only [mul_neg, mul_one] using hexp
  have hbase : HasDerivAt (fun t : ℝ ↦ 1 + Real.exp (-t)) (-Real.exp (-x)) x :=
    hnum.const_add (1 : ℝ)
  have hden : HasDerivAt (fun t : ℝ ↦ (1 + Real.exp (-t)) ^ 2)
      (2 * (1 + Real.exp (-x)) ^ 1 * (-Real.exp (-x))) x :=
    hbase.pow 2
  convert hnum.div hden hden_sq_ne using 1
  field_simp [hden_ne]
  ring

private lemma deriv2_logistic (x : ℝ) :
    deriv^[2] (fun t : ℝ ↦ (1 + Real.exp (-t))⁻¹) x =
      Real.exp (-x) * (Real.exp (-x) - 1) / (1 + Real.exp (-x)) ^ 3 := by
  change deriv (deriv (fun t : ℝ ↦ (1 + Real.exp (-t))⁻¹)) x = _
  have hfun : deriv (fun t : ℝ ↦ (1 + Real.exp (-t))⁻¹) =
      fun t : ℝ ↦ Real.exp (-t) / (1 + Real.exp (-t)) ^ 2 :=
    funext deriv_logistic
  rw [hfun]
  exact (hasDerivAt_deriv_logistic x).deriv

/-- Along `x ↦ ![x, 0]`, coordinate `0` of normalized `Finset.softmax` on `Fin 2` is strictly
concave on `[0, ∞)`. -/
theorem strictConcaveOn_softmax_fin2_Ici :
    StrictConcaveOn ℝ (Set.Ici (0 : ℝ))
      (fun x ↦ Finset.softmax (Finset.univ : Finset (Fin 2)) ![x, 0] 0) := by
  have hfun : (fun x : ℝ ↦ Finset.softmax (Finset.univ : Finset (Fin 2)) ![x, 0] 0) =
      fun x : ℝ ↦ (1 + Real.exp (-x))⁻¹ :=
    funext softmax_fin2_slice_eq_inv
  rw [hfun]
  refine strictConcaveOn_of_deriv2_neg (convex_Ici (0 : ℝ)) ?_ ?_
  · refine Continuous.continuousOn ?_
    refine Continuous.inv₀ (continuous_const.add (Real.continuous_exp.comp continuous_neg)) ?_
    intro x
    positivity
  · intro x hx
    rw [interior_Ici] at hx
    rw [deriv2_logistic]
    have hlt1 : Real.exp (-x) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hx)
    have hexp_pos : 0 < Real.exp (-x) := Real.exp_pos (-x)
    have hden_pos : 0 < (1 + Real.exp (-x)) ^ 3 := by positivity
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hexp_pos (sub_neg.mpr hlt1)) hden_pos

/-- Along `x ↦ ![x, 0]`, coordinate `0` of normalized `Finset.softmax` on `Fin 2` is strictly
convex on `(-∞, 0]`. -/
theorem strictConvexOn_softmax_fin2_Iic :
    StrictConvexOn ℝ (Set.Iic (0 : ℝ))
      (fun x ↦ Finset.softmax (Finset.univ : Finset (Fin 2)) ![x, 0] 0) := by
  have hfun : (fun x : ℝ ↦ Finset.softmax (Finset.univ : Finset (Fin 2)) ![x, 0] 0) =
      fun x : ℝ ↦ (1 + Real.exp (-x))⁻¹ :=
    funext softmax_fin2_slice_eq_inv
  rw [hfun]
  refine strictConvexOn_of_deriv2_pos (convex_Iic (0 : ℝ)) ?_ ?_
  · refine Continuous.continuousOn ?_
    refine Continuous.inv₀ (continuous_const.add (Real.continuous_exp.comp continuous_neg)) ?_
    intro x
    positivity
  · intro x hx
    rw [interior_Iic] at hx
    rw [deriv2_logistic]
    have hgt1 : 1 < Real.exp (-x) := Real.one_lt_exp_iff.mpr (neg_pos.mpr hx)
    have hexp_pos : 0 < Real.exp (-x) := Real.exp_pos (-x)
    have hden_pos : 0 < (1 + Real.exp (-x)) ^ 3 := by positivity
    exact div_pos (mul_pos hexp_pos (sub_pos.mpr hgt1)) hden_pos

private lemma logistic_midpoint_ineq {t : ℝ} (ht_pos : 0 < t) (ht_lt : t < 1) :
    (1 / 2 + 1 / (1 + t ^ 2)) / 2 < 1 / (1 + t) := by
  have hden1 : 0 < 1 + t ^ 2 := by positivity
  have hden2 : 0 < 1 + t := by positivity
  have hdiff : 1 / (1 + t) - (1 / 2 + 1 / (1 + t ^ 2)) / 2 =
      (1 - t) ^ 3 / (4 * (1 + t) * (1 + t ^ 2)) := by
    field_simp
    ring
  rw [← sub_pos, hdiff]
  have hcube : 0 < (1 - t) ^ 3 := pow_pos (sub_pos.mpr ht_lt) 3
  positivity

/-- Quantitative midpoint violation of convexity for normalized `Finset.softmax` on `Fin 2 → ℝ`
at `z₁ = ![0, 0]` and `z₂ = ![4, 0]`. -/
theorem softmax_midpoint_zero_four :
    Finset.softmax (Finset.univ : Finset (Fin 2)) ![0, 0] 0 = 1 / 2 ∧
      Finset.softmax (Finset.univ : Finset (Fin 2)) ![4, 0] 0 = 1 / (1 + Real.exp (-4)) ∧
      Finset.softmax (Finset.univ : Finset (Fin 2)) ![2, 0] 0 = 1 / (1 + Real.exp (-2)) ∧
      (Finset.softmax (Finset.univ : Finset (Fin 2)) ![0, 0] 0 +
          Finset.softmax (Finset.univ : Finset (Fin 2)) ![4, 0] 0) / 2 <
        Finset.softmax (Finset.univ : Finset (Fin 2)) ![2, 0] 0 := by
  have h0 : Finset.softmax (Finset.univ : Finset (Fin 2)) ![0, 0] 0 = 1 / 2 := by
    rw [softmax_fin2_slice_eq_inv]
    norm_num [one_div]
  have h4 : Finset.softmax (Finset.univ : Finset (Fin 2)) ![4, 0] 0 =
      1 / (1 + Real.exp (-4)) := by
    rw [softmax_fin2_slice_eq_inv, one_div]
  have h2 : Finset.softmax (Finset.univ : Finset (Fin 2)) ![2, 0] 0 =
      1 / (1 + Real.exp (-2)) := by
    rw [softmax_fin2_slice_eq_inv, one_div]
  refine ⟨h0, h4, h2, ?_⟩
  rw [h0, h4, h2]
  have hsq : Real.exp (-4 : ℝ) = (Real.exp (-2 : ℝ)) ^ 2 := by
    rw [← Real.exp_nat_mul]
    norm_num
  rw [hsq]
  exact logistic_midpoint_ineq (Real.exp_pos (-2)) (Real.exp_lt_one_iff.mpr (by norm_num))

/-- Quantitative midpoint violation of concavity for normalized `Finset.softmax` on `Fin 2 → ℝ`
at `z₁ = ![-4, 0]` and `z₂ = ![0, 0]`. -/
theorem softmax_midpoint_neg_four_zero :
    Finset.softmax (Finset.univ : Finset (Fin 2)) ![-4, 0] 0 = 1 / (1 + Real.exp 4) ∧
      Finset.softmax (Finset.univ : Finset (Fin 2)) ![0, 0] 0 = 1 / 2 ∧
      Finset.softmax (Finset.univ : Finset (Fin 2)) ![-2, 0] 0 = 1 / (1 + Real.exp 2) ∧
      Finset.softmax (Finset.univ : Finset (Fin 2)) ![-2, 0] 0 <
        (Finset.softmax (Finset.univ : Finset (Fin 2)) ![-4, 0] 0 +
          Finset.softmax (Finset.univ : Finset (Fin 2)) ![0, 0] 0) / 2 := by
  have hm4 : Finset.softmax (Finset.univ : Finset (Fin 2)) ![-4, 0] 0 =
      1 / (1 + Real.exp 4) := by
    rw [softmax_fin2_slice_eq_inv, neg_neg, one_div]
  have h0 : Finset.softmax (Finset.univ : Finset (Fin 2)) ![0, 0] 0 = 1 / 2 := by
    rw [softmax_fin2_slice_eq_inv]
    norm_num [one_div]
  have hm2 : Finset.softmax (Finset.univ : Finset (Fin 2)) ![-2, 0] 0 =
      1 / (1 + Real.exp 2) := by
    rw [softmax_fin2_slice_eq_inv, neg_neg, one_div]
  refine ⟨hm4, h0, hm2, ?_⟩
  rw [hm4, h0, hm2]
  set s : ℝ := Real.exp (-2 : ℝ)
  have hs_pos : 0 < s := Real.exp_pos (-2)
  have hs_lt : s < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have h2s : Real.exp (2 : ℝ) * s = 1 := by
    dsimp [s]
    rw [← Real.exp_add]
    norm_num
  have h4s : Real.exp (4 : ℝ) * s ^ 2 = 1 := by
    have hexp4 : Real.exp (4 : ℝ) = (Real.exp (2 : ℝ)) ^ 2 := by
      rw [← Real.exp_nat_mul]
      norm_num
    calc
      Real.exp (4 : ℝ) * s ^ 2 = (Real.exp (2 : ℝ) * s) ^ 2 := by rw [hexp4, mul_pow]
      _ = 1 := by rw [h2s, one_pow]
  have hcomp1 : 1 / (1 + Real.exp (4 : ℝ)) = 1 - 1 / (1 + s ^ 2) := by
    have h4 : Real.exp (4 : ℝ) = (s ^ 2)⁻¹ := eq_inv_of_mul_eq_one_left h4s
    rw [h4]
    have hs2 : s ^ 2 ≠ 0 := pow_ne_zero 2 hs_pos.ne'
    field_simp
    ring
  have hcomp2 : 1 / (1 + Real.exp (2 : ℝ)) = 1 - 1 / (1 + s) := by
    have h2 : Real.exp (2 : ℝ) = s⁻¹ := eq_inv_of_mul_eq_one_left h2s
    rw [h2]
    have hs_ne : s ≠ 0 := hs_pos.ne'
    field_simp
    ring
  rw [hcomp1, hcomp2]
  linarith [logistic_midpoint_ineq hs_pos hs_lt]

/-- Normalized `Finset.softmax` on `Fin 2 → ℝ` (at coordinate `0`) is NOT convex on `Set.univ`,
refuting the prose statement that softmax is convex in its argument. -/
theorem not_convexOn_softmax_univ :
    ¬ ConvexOn ℝ Set.univ (fun z : Fin 2 → ℝ ↦ Finset.softmax Finset.univ z 0) := by
  intro hconv
  have hmid := hconv.2 (Set.mem_univ (![0, 0] : Fin 2 → ℝ))
    (Set.mem_univ (![4, 0] : Fin 2 → ℝ)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  have hvec : (1 / 2 : ℝ) • (![0, 0] : Fin 2 → ℝ) + (1 / 2 : ℝ) • ![4, 0] = ![2, 0] := by
    ext i
    fin_cases i <;> norm_num
  rw [hvec] at hmid
  have hstrict := softmax_midpoint_zero_four.2.2.2
  dsimp at hmid
  linarith

/-- Normalized `Finset.softmax` on `Fin 2 → ℝ` (at coordinate `0`) is NOT concave on `Set.univ`. -/
theorem not_concaveOn_softmax_univ :
    ¬ ConcaveOn ℝ Set.univ (fun z : Fin 2 → ℝ ↦ Finset.softmax Finset.univ z 0) := by
  intro hconc
  have hmid := hconc.2 (Set.mem_univ (![-4, 0] : Fin 2 → ℝ))
    (Set.mem_univ (![0, 0] : Fin 2 → ℝ)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  have hvec : (1 / 2 : ℝ) • (![-4, 0] : Fin 2 → ℝ) + (1 / 2 : ℝ) • ![0, 0] = ![-2, 0] := by
    ext i
    fin_cases i <;> norm_num
  rw [hvec] at hmid
  have hstrict := softmax_midpoint_neg_four_zero.2.2.2
  dsimp at hmid
  linarith

end ConvexityAndSoftmaxCounterexample

/-! ### 2. Exact Gaussian MGF Identity for Score Noise and `1 / m` Scaling -/

section GaussianScoreNoise

/-- For any base score `s` and noise scale `σ`, `x ↦ Real.exp (s + x)` is integrable against the
centered Gaussian law `gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩`. -/
theorem integrable_exp_add_gaussianReal (s σ : ℝ) :
    Integrable (fun x ↦ Real.exp (s + x)) (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) := by
  have hmul : (fun x : ℝ ↦ Real.exp (s + x)) = fun x : ℝ ↦ Real.exp s * Real.exp (1 * x) := by
    ext x
    rw [Real.exp_add, one_mul]
  rw [hmul]
  exact (integrable_exp_mul_gaussianReal (μ := 0) (v := ⟨σ ^ 2, sq_nonneg σ⟩) 1).const_mul _

/-- For any random variable `ε` distributed as `gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩` under `μ`,
`ω ↦ Real.exp (s + ε ω)` is `μ`-integrable. -/
theorem integrable_exp_add_of_hasLaw_gaussianReal {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {ε : Ω → ℝ} (s σ : ℝ)
    (hε : HasLaw ε (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) μ) :
    Integrable (fun ω ↦ Real.exp (s + ε ω)) μ := by
  have hmap : Integrable (fun x : ℝ ↦ Real.exp (s + x)) (μ.map ε) := by
    rw [hε.map_eq]
    exact integrable_exp_add_gaussianReal s σ
  exact (integrable_map_measure (by fun_prop) hε.aemeasurable).mp hmap

/-- Exact Gaussian MGF identity for score perturbations: under `gaussianReal 0 ⟨σ ^ 2, _⟩`
(`0 ≤ σ`), `∫ x, Real.exp (s + x) = Real.exp s * Real.exp (σ ^ 2 / 2)`. -/
theorem integral_exp_add_gaussianReal (s σ : ℝ) (hσ : 0 ≤ σ) :
    ∫ x, Real.exp (s + x) ∂gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩ =
      Real.exp s * Real.exp (σ ^ 2 / 2) := by
  let v : ℝ≥0 := ⟨σ ^ 2, by rw [sq]; exact mul_nonneg hσ hσ⟩
  have hv : (v : ℝ) = σ ^ 2 := rfl
  have hsplit : (fun x : ℝ ↦ Real.exp (s + x)) = fun x : ℝ ↦ Real.exp s * Real.exp (1 * x) := by
    ext x
    rw [Real.exp_add, one_mul]
  change ∫ x, Real.exp (s + x) ∂gaussianReal 0 v = Real.exp s * Real.exp (σ ^ 2 / 2)
  rw [hsplit, integral_const_mul]
  have hmgf : ∫ x : ℝ, Real.exp (1 * x) ∂gaussianReal 0 v = mgf id (gaussianReal 0 v) 1 := rfl
  rw [hmgf]
  have hval : mgf id (gaussianReal 0 v) 1 = Real.exp (σ ^ 2 / 2) := by
    simp [mgf_id_gaussianReal, hv]
  rw [hval]

/-- Exact Gaussian MGF identity for a score perturbation `ε` having law
`gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩` (`0 ≤ σ`) under `μ`:
`∫ ω, Real.exp (s + ε ω) ∂μ = Real.exp s * Real.exp (σ ^ 2 / 2)`. -/
theorem integral_exp_add_of_hasLaw_gaussianReal {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {ε : Ω → ℝ} (s σ : ℝ) (hσ : 0 ≤ σ)
    (hε : HasLaw ε (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) μ) :
    ∫ ω, Real.exp (s + ε ω) ∂μ = Real.exp s * Real.exp (σ ^ 2 / 2) := by
  have hcont : Continuous (fun x : ℝ ↦ Real.exp (s + x)) :=
    Real.continuous_exp.comp (continuous_const.add continuous_id)
  calc
    ∫ ω, Real.exp (s + ε ω) ∂μ = ∫ x, Real.exp (s + x) ∂(μ.map ε) :=
      (integral_map hε.aemeasurable hcont.aestronglyMeasurable).symm
    _ = ∫ x, Real.exp (s + x) ∂gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩ := by rw [hε.map_eq]
    _ = Real.exp s * Real.exp (σ ^ 2 / 2) := integral_exp_add_gaussianReal s σ hσ

/-- Exponential variance amplification: for any strictly positive standard deviation `0 < σ` and
score `s`, `Real.exp s < Real.exp s * Real.exp (σ ^ 2 / 2)`. -/
theorem strictMono_exp_half_sq (s : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    Real.exp s < Real.exp s * Real.exp (σ ^ 2 / 2) := by
  have hamp : 1 < Real.exp (σ ^ 2 / 2) :=
    Real.one_lt_exp_iff.mpr (div_pos (sq_pos_of_pos hσ) two_pos)
  exact lt_mul_of_one_lt_right (Real.exp_pos s) hamp

/-- The Gaussian exponential amplification factor `σ ↦ Real.exp (σ ^ 2 / 2)` is strictly
monotone on `[0, ∞)`. -/
theorem strictMonoOn_exp_half_sq :
    StrictMonoOn (fun σ : ℝ ↦ Real.exp (σ ^ 2 / 2)) (Set.Ici (0 : ℝ)) := by
  intro σ₁ hσ₁ σ₂ hσ₂ hlt
  rw [Real.exp_lt_exp]
  have hsq : σ₁ ^ 2 < σ₂ ^ 2 := by
    nlinarith [Set.mem_Ici.mp hσ₁, Set.mem_Ici.mp hσ₂]
  linarith

/-- Strictly positive Gaussian score noise strictly amplifies expected unnormalized exponential
weights: `Real.exp s < ∫ x, Real.exp (s + x) ∂gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩`. -/
theorem exp_lt_integral_exp_add_gaussianReal (s : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    Real.exp s < ∫ x, Real.exp (s + x) ∂gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩ := by
  rw [integral_exp_add_gaussianReal s σ hσ.le]
  exact strictMono_exp_half_sq s hσ

/-- Strictly positive Gaussian score noise `ε ~ gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩` strictly
amplifies expected unnormalized exponential weights under `μ`. -/
theorem exp_lt_integral_exp_add_of_hasLaw_gaussianReal {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {ε : Ω → ℝ} (s : ℝ) {σ : ℝ} (hσ : 0 < σ)
    (hε : HasLaw ε (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) μ) :
    Real.exp s < ∫ ω, Real.exp (s + ε ω) ∂μ := by
  rw [integral_exp_add_of_hasLaw_gaussianReal s σ hσ.le hε]
  exact strictMono_exp_half_sq s hσ

/-- Monotone `1 / m` decay of the Gaussian exponential amplification factor: if `0 < c` and
`0 < m₁ < m₂`, then `Real.exp (c / (2 * m₂)) < Real.exp (c / (2 * m₁))`. -/
theorem exp_half_div_lt_of_lt {c m₁ m₂ : ℝ} (hc : 0 < c) (hm₁ : 0 < m₁) (hm : m₁ < m₂) :
    Real.exp (c / (2 * m₂)) < Real.exp (c / (2 * m₁)) := by
  rw [Real.exp_lt_exp]
  have h2m₁ : 0 < 2 * m₁ := by positivity
  have h2m : 2 * m₁ < 2 * m₂ := by linarith
  exact div_lt_div_of_pos_left hc h2m₁ h2m

/-- Variance scaling `σ² = c / m` (`c > 0`, `0 < m₁ < m₂`) strictly reduces the Gaussian
amplification factor `Real.exp (σ ^ 2 / 2)`. -/
theorem amp_factor_lt_of_inv_proj_lt {c m₁ m₂ σ₁ σ₂ : ℝ} (hc : 0 < c) (hm₁ : 0 < m₁)
    (hm : m₁ < m₂) (hσ₁ : σ₁ ^ 2 = c / m₁) (hσ₂ : σ₂ ^ 2 = c / m₂) :
    Real.exp (σ₂ ^ 2 / 2) < Real.exp (σ₁ ^ 2 / 2) := by
  rw [hσ₁, hσ₂, div_div, div_div, mul_comm m₂ 2, mul_comm m₁ 2]
  exact exp_half_div_lt_of_lt hc hm₁ hm

/-- Increasing projection count `0 < m₁ < m₂` with score-noise variance `σ² = c / m` (`c > 0`)
strictly lowers the expected unnormalized exponential score weight. -/
theorem integral_exp_add_lt_of_inv_proj_lt {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} {ε₁ : Ω₁ → ℝ} {ε₂ : Ω₂ → ℝ}
    (s c m₁ m₂ σ₁ σ₂ : ℝ) (hc : 0 < c) (hm₁ : 0 < m₁) (hm : m₁ < m₂)
    (hσ₁_nn : 0 ≤ σ₁) (hσ₂_nn : 0 ≤ σ₂) (hσ₁ : σ₁ ^ 2 = c / m₁) (hσ₂ : σ₂ ^ 2 = c / m₂)
    (hε₁ : HasLaw ε₁ (gaussianReal 0 ⟨σ₁ ^ 2, sq_nonneg σ₁⟩) μ₁)
    (hε₂ : HasLaw ε₂ (gaussianReal 0 ⟨σ₂ ^ 2, sq_nonneg σ₂⟩) μ₂) :
    ∫ ω, Real.exp (s + ε₂ ω) ∂μ₂ < ∫ ω, Real.exp (s + ε₁ ω) ∂μ₁ := by
  rw [integral_exp_add_of_hasLaw_gaussianReal s σ₁ hσ₁_nn hε₁,
    integral_exp_add_of_hasLaw_gaussianReal s σ₂ hσ₂_nn hε₂]
  exact mul_lt_mul_of_pos_left (amp_factor_lt_of_inv_proj_lt hc hm₁ hm hσ₁ hσ₂) (Real.exp_pos s)

end GaussianScoreNoise

/-! ### 3. General Zero-Mean Score Noise Jensen Amplification and Residual Bias -/

section GeneralZeroMeanJensen

/-- **Jensen's inequality for zero-mean score noise**: for any `μ`-integrable zero-mean random
perturbation `ε : Ω → ℝ` on a probability space such that `ω ↦ Real.exp (s + ε ω)` is
integrable, `Real.exp s ≤ ∫ ω, Real.exp (s + ε ω) ∂μ`. -/
theorem exp_le_integral_exp_add_of_zero_mean {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ε : Ω → ℝ} (s : ℝ) (hε : Integrable ε μ)
    (hexp : Integrable (fun ω ↦ Real.exp (s + ε ω)) μ) (hmean : ∫ ω, ε ω ∂μ = 0) :
    Real.exp s ≤ ∫ ω, Real.exp (s + ε ω) ∂μ := by
  have hint_sε : Integrable (fun ω ↦ s + ε ω) μ := (integrable_const s).add hε
  have hmean_sε : ∫ ω, (s + ε ω) ∂μ = s := by
    rw [integral_add (integrable_const s) hε, integral_const, probReal_univ,
      smul_eq_mul, one_mul, hmean, add_zero]
  have hcomp : (Real.exp ∘ fun ω ↦ s + ε ω) = fun ω ↦ Real.exp (s + ε ω) := rfl
  have hjensen := convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
    (ae_of_all _ fun _ ↦ Set.mem_univ _) hint_sε (hcomp ▸ hexp)
  simpa only [Function.comp_apply, hmean_sε] using hjensen

/-- **Strict Jensen amplification for non-degenerate zero-mean score noise**: if `ε : Ω → ℝ` has
mean zero under a probability measure `μ` and is not `μ`-a.e. zero, then
`Real.exp s < ∫ ω, Real.exp (s + ε ω) ∂μ`. -/
theorem exp_lt_integral_exp_add_of_nonconst {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ε : Ω → ℝ} (s : ℝ) (hε : Integrable ε μ)
    (hexp : Integrable (fun ω ↦ Real.exp (s + ε ω)) μ) (hmean : ∫ ω, ε ω ∂μ = 0)
    (hnonzero : ¬ (∀ᵐ ω ∂μ, ε ω = 0)) :
    Real.exp s < ∫ ω, Real.exp (s + ε ω) ∂μ := by
  have hint_sε : Integrable (fun ω ↦ s + ε ω) μ := (integrable_const s).add hε
  have hmean_sε : ∫ ω, (s + ε ω) ∂μ = s := by
    rw [integral_add (integrable_const s) hε, integral_const, probReal_univ,
      smul_eq_mul, one_mul, hmean, add_zero]
  have havg_sε : ⨍ ω, (s + ε ω) ∂μ = s := by
    rw [average_eq_integral, hmean_sε]
  have hcomp : (Real.exp ∘ fun ω ↦ s + ε ω) = fun ω ↦ Real.exp (s + ε ω) := rfl
  have hstrict := strictConvexOn_exp.ae_eq_const_or_map_average_lt
    Real.continuous_exp.continuousOn isClosed_univ (ae_of_all _ fun _ ↦ Set.mem_univ _)
    hint_sε (hcomp ▸ hexp)
  rcases hstrict with hconst | hlt
  · exfalso
    apply hnonzero
    filter_upwards [hconst] with ω hω
    change s + ε ω = ⨍ ω', (s + ε ω') ∂μ at hω
    rw [havg_sε] at hω
    linarith
  · simpa only [Function.comp_apply, havg_sε, average_eq_integral] using hlt

/-- **Heterogeneous variance bias on equal-score keys**: given key scores `s : Fin S → ℝ` with
`s i = s j` and centered Gaussian score perturbations `ε k ~ N(0, (σ k)²)` satisfying
`0 ≤ σ j < σ i`, the expected unnormalized softmax numerator at key `i` strictly exceeds that at
key `j`. -/
theorem integral_exp_add_lt_of_eq_score_of_std_lt {S : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (s σ : Fin S → ℝ) (hσ : ∀ k, 0 ≤ σ k) (ε : Fin S → Ω → ℝ)
    (hε : ∀ k, HasLaw (ε k) (gaussianReal 0 ⟨(σ k) ^ 2, sq_nonneg (σ k)⟩) μ)
    {i j : Fin S} (hs : s i = s j) (hσ_lt : σ j < σ i) :
    ∫ ω, Real.exp (s j + ε j ω) ∂μ < ∫ ω, Real.exp (s i + ε i ω) ∂μ := by
  rw [integral_exp_add_of_hasLaw_gaussianReal (s j) (σ j) (hσ j) (hε j),
    integral_exp_add_of_hasLaw_gaussianReal (s i) (σ i) (hσ i) (hε i), hs]
  exact mul_lt_mul_of_pos_left
    (strictMonoOn_exp_half_sq (Set.mem_Ici.mpr (hσ j)) (Set.mem_Ici.mpr (hσ i)) hσ_lt)
    (Real.exp_pos (s j))

/-- Exact ratio of expected unnormalized softmax weights for two keys with equal base score
`s i = s j` and Gaussian score perturbations of scales `σ i`, `σ j`:
`E[exp(s i + ε i)] / E[exp(s j + ε j)] = exp(((σ i)² - (σ j)²) / 2)`. -/
theorem integral_exp_add_div_eq_of_eq_score {S : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (s σ : Fin S → ℝ) (hσ : ∀ k, 0 ≤ σ k) (ε : Fin S → Ω → ℝ)
    (hε : ∀ k, HasLaw (ε k) (gaussianReal 0 ⟨(σ k) ^ 2, sq_nonneg (σ k)⟩) μ)
    {i j : Fin S} (hs : s i = s j) :
    (∫ ω, Real.exp (s i + ε i ω) ∂μ) / (∫ ω, Real.exp (s j + ε j ω) ∂μ) =
      Real.exp (((σ i) ^ 2 - (σ j) ^ 2) / 2) := by
  rw [integral_exp_add_of_hasLaw_gaussianReal (s i) (σ i) (hσ i) (hε i),
    integral_exp_add_of_hasLaw_gaussianReal (s j) (σ j) (hσ j) (hε j), hs,
    mul_div_mul_left _ _ (Real.exp_ne_zero (s j)), ← Real.exp_sub]
  congr 1
  ring

/-- For equal base scores `s i = s j` and `0 ≤ σ j < σ i`, the expected unnormalized attention
weight ratio strictly exceeds `1`. -/
theorem one_lt_integral_exp_add_div_of_eq_score {S : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (s σ : Fin S → ℝ) (hσ : ∀ k, 0 ≤ σ k) (ε : Fin S → Ω → ℝ)
    (hε : ∀ k, HasLaw (ε k) (gaussianReal 0 ⟨(σ k) ^ 2, sq_nonneg (σ k)⟩) μ)
    {i j : Fin S} (hs : s i = s j) (hσ_lt : σ j < σ i) :
    1 < (∫ ω, Real.exp (s i + ε i ω) ∂μ) / (∫ ω, Real.exp (s j + ε j ω) ∂μ) := by
  rw [integral_exp_add_div_eq_of_eq_score s σ hσ ε hε hs, Real.one_lt_exp_iff]
  have hsq : (σ j) ^ 2 < (σ i) ^ 2 := by nlinarith [hσ j, hσ i]
  linarith

/-- **Residual-norm bias on unnormalized softmax weights**: when key score perturbations satisfy
`ε k ~ N(0, (σ k)²)` with `(σ k)² = c * ‖e k‖² / m` (`c > 0`, `m > 0`) from quantization residuals
`e : Fin S → E`, a key `i` with equal base score `s i = s j` and strictly larger residual norm
`‖e j‖ < ‖e i‖` receives strictly larger expected unnormalized exponential weight. -/
theorem integral_exp_add_lt_of_residual_norm_lt {S : ℕ} {E Ω : Type*} [NormedAddCommGroup E]
    [MeasurableSpace Ω] {μ : Measure Ω} (s σ : Fin S → ℝ) (hσ : ∀ k, 0 ≤ σ k)
    (e : Fin S → E) (ε : Fin S → Ω → ℝ) (c m : ℝ) (hc : 0 < c) (hm : 0 < m)
    (hvar : ∀ k, (σ k) ^ 2 = c * ‖e k‖ ^ 2 / m)
    (hε : ∀ k, HasLaw (ε k) (gaussianReal 0 ⟨(σ k) ^ 2, sq_nonneg (σ k)⟩) μ)
    {i j : Fin S} (hs : s i = s j) (he_lt : ‖e j‖ < ‖e i‖) :
    ∫ ω, Real.exp (s j + ε j ω) ∂μ < ∫ ω, Real.exp (s i + ε i ω) ∂μ := by
  have hsq_lt : (σ j) ^ 2 < (σ i) ^ 2 := by
    rw [hvar j, hvar i]
    have hnorm_sq : ‖e j‖ ^ 2 < ‖e i‖ ^ 2 := by nlinarith [norm_nonneg (e j), norm_nonneg (e i)]
    exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hnorm_sq hc) hm
  have hσ_lt : σ j < σ i := by
    by_contra hge
    push Not at hge
    have : (σ i) ^ 2 ≤ (σ j) ^ 2 := by nlinarith [hσ i, hσ j]
    linarith
  exact integral_exp_add_lt_of_eq_score_of_std_lt s σ hσ ε hε hs hσ_lt

end GeneralZeroMeanJensen

/-! ### 4. V-Path Linearity (Zero Jensen Bias) -/

section VPathLinearity

/-- **V-path linearity (zero Jensen bias)**: for any fixed attention weights `a : Fin S → ℝ` and
unbiased integrable random value matrix `Vhat : Ω → Fin S → Fin d → ℝ` (`∫ ω, Vhat ω i j = V i j`),
the expected attention output equals the exact linear combination `∑ i, a i * V i j`. -/
theorem integral_vPath_eq_sum {S d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (a : Fin S → ℝ) (Vhat : Ω → Fin S → Fin d → ℝ) (V : Fin S → Fin d → ℝ)
    (hint : ∀ i j, Integrable (fun ω ↦ Vhat ω i j) μ)
    (hmean : ∀ i j, ∫ ω, Vhat ω i j ∂μ = V i j) (j : Fin d) :
    ∫ ω, (∑ i, a i * Vhat ω i j) ∂μ = ∑ i, a i * V i j := by
  rw [integral_finsetSum Finset.univ (fun i _ ↦ (hint i j).const_mul (a i))]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_const_mul, hmean i j]

/-- **Unbiasedness of additive zero-mean V-path noise**: adding zero-mean integrable value noise
`η ω i j` leaves the expected attention output unchanged at every coordinate `j`. -/
theorem integral_vPath_add_zero_mean {S d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (a : Fin S → ℝ) (V : Fin S → Fin d → ℝ)
    (η : Ω → Fin S → Fin d → ℝ) (hint : ∀ i j, Integrable (fun ω ↦ η ω i j) μ)
    (hmean : ∀ i j, ∫ ω, η ω i j ∂μ = 0) (j : Fin d) :
    ∫ ω, (∑ i, a i * (V i j + η ω i j)) ∂μ = ∑ i, a i * V i j := by
  refine integral_vPath_eq_sum a (fun ω i j ↦ V i j + η ω i j) V ?_ ?_ j
  · intro i k
    exact (integrable_const (V i k)).add (hint i k)
  · intro i k
    rw [integral_add (integrable_const (V i k)) (hint i k), integral_const,
      probReal_univ, smul_eq_mul, one_mul, hmean i k, add_zero]

/-- **Shift equivariance on the probability simplex**: when fixed attention weights `a : Fin S → ℝ`
sum to `1`, shifting every random value entry `Vhat ω i j` by a constant `c` shifts the expected
output by `c` exactly (with zero Jensen distortion). -/
theorem integral_vPath_of_simplex_add_const {S d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (a : Fin S → ℝ) (ha : ∑ i, a i = 1)
    (Vhat : Ω → Fin S → Fin d → ℝ) (V : Fin S → Fin d → ℝ)
    (hint : ∀ i j, Integrable (fun ω ↦ Vhat ω i j) μ)
    (hmean : ∀ i j, ∫ ω, Vhat ω i j ∂μ = V i j) (c : ℝ) (j : Fin d) :
    ∫ ω, (∑ i, a i * (Vhat ω i j + c)) ∂μ = (∑ i, a i * V i j) + c := by
  have hint' : ∀ i k, Integrable (fun ω ↦ Vhat ω i k + c) μ :=
    fun i k ↦ (hint i k).add (integrable_const c)
  have hmean' : ∀ i k, ∫ ω, (Vhat ω i k + c) ∂μ = V i k + c := by
    intro i k
    rw [integral_add (hint i k) (integrable_const c), hmean i k, integral_const,
      probReal_univ, smul_eq_mul, one_mul]
  rw [integral_vPath_eq_sum a (fun ω i k ↦ Vhat ω i k + c) (fun i k ↦ V i k + c) hint' hmean' j]
  simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, ha, one_mul]

/-- When attention weights `a := Finset.univ.softmax scores` come from exact scores on a nonempty
key sequence (`0 < S`), `a` is a simplex weight vector on `Fin S` and the V-path expectation of any
unbiased integrable value estimator `Vhat` recovers `∑ i, a i * V i j` exactly. -/
theorem integral_vPath_softmax_eq_sum {S d : ℕ} (hS : 0 < S) {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (scores : Fin S → ℝ) (Vhat : Ω → Fin S → Fin d → ℝ)
    (V : Fin S → Fin d → ℝ) (hint : ∀ i j, Integrable (fun ω ↦ Vhat ω i j) μ)
    (hmean : ∀ i j, ∫ ω, Vhat ω i j ∂μ = V i j) (j : Fin d) :
    (Finset.univ : Finset (Fin S)).IsSimplexWeightOn
        ((Finset.univ : Finset (Fin S)).softmax scores) ∧
      ∫ ω, (∑ i, (Finset.univ : Finset (Fin S)).softmax scores i * Vhat ω i j) ∂μ =
        ∑ i, (Finset.univ : Finset (Fin S)).softmax scores i * V i j := by
  have hne : (Finset.univ : Finset (Fin S)).Nonempty := ⟨⟨0, hS⟩, Finset.mem_univ _⟩
  exact ⟨Finset.isSimplexWeightOn_softmax hne scores,
    integral_vPath_eq_sum _ Vhat V hint hmean j⟩

end VPathLinearity

/-! ### 5. Joint Intended-Domain Non-Vacuity Witnesses -/

section Witnesses

/-- **Non-vacuity witness for Gaussian Jensen amplification**: on `(ℝ, gaussianReal 0 1)` with
score `s = 1` and `ε = id`, the perturbation has mean `0`, is not a.e. zero, satisfies the exact
Gaussian MGF identity `∫ x, exp (1 + x) = exp 1 * exp (1 / 2)`, and strictly exceeds `exp 1`. -/
theorem jensenSoftmax_gaussian_witness :
    HasLaw (id : ℝ → ℝ) (gaussianReal 0 ⟨(1 : ℝ) ^ 2, sq_nonneg 1⟩) (gaussianReal 0 1) ∧
      (∫ x : ℝ, (id x) ∂gaussianReal 0 1 = 0) ∧
      ¬ (∀ᵐ x ∂gaussianReal 0 1, (id x) = 0) ∧
      ∫ x : ℝ, Real.exp (1 + id x) ∂gaussianReal 0 1 = Real.exp 1 * Real.exp (1 ^ 2 / 2) ∧
      Real.exp 1 < ∫ x : ℝ, Real.exp (1 + id x) ∂gaussianReal 0 1 := by
  have hlaw : HasLaw (id : ℝ → ℝ) (gaussianReal 0 ⟨(1 : ℝ) ^ 2, sq_nonneg 1⟩)
      (gaussianReal 0 1) := by
    have hv : (⟨(1 : ℝ) ^ 2, sq_nonneg 1⟩ : NNReal) = 1 := by
      ext
      norm_num
    rw [hv]
    exact ⟨measurable_id.aemeasurable, Measure.map_id⟩
  refine ⟨hlaw, integral_id_gaussianReal, ?_,
    integral_exp_add_of_hasLaw_gaussianReal 1 1 zero_le_one hlaw,
    exp_lt_integral_exp_add_of_hasLaw_gaussianReal 1 one_pos hlaw⟩
  intro hae
  have hzero : ∫ x : ℝ, Real.exp (1 + id x) ∂gaussianReal 0 1 = Real.exp 1 := by
    have hae_exp : (fun x : ℝ ↦ Real.exp (1 + id x)) =ᵐ[gaussianReal 0 1] fun _ ↦ Real.exp 1 := by
      filter_upwards [hae] with x hx
      change x = 0 at hx
      simp [hx]
    rw [integral_congr_ae hae_exp, integral_const, probReal_univ, smul_eq_mul, one_mul]
  have hamp := exp_lt_integral_exp_add_of_hasLaw_gaussianReal 1 one_pos hlaw
  linarith

/-- **Non-vacuity witness for heterogeneous residual bias**: on `(ℝ, gaussianReal 0 1)` with two
equal-score keys `s = ![0, 0]` and heterogeneous standard deviations `σ = ![2, 1]`, the key with
larger noise scale `σ 0 = 2` receives strictly higher expected unnormalized exponential weight than
the key with `σ 1 = 1`. -/
theorem jensenSoftmax_heterogeneous_witness :
    let μ : Measure ℝ := gaussianReal 0 1
    let s : Fin 2 → ℝ := ![0, 0]
    let σ : Fin 2 → ℝ := ![2, 1]
    let ε : Fin 2 → ℝ → ℝ := ![fun x ↦ 2 * x, id]
    (∀ k, HasLaw (ε k) (gaussianReal 0 ⟨(σ k) ^ 2, sq_nonneg (σ k)⟩) μ) ∧
      ∫ x, Real.exp (s 1 + ε 1 x) ∂μ < ∫ x, Real.exp (s 0 + ε 0 x) ∂μ := by
  dsimp only
  have hlaw_id : HasLaw (id : ℝ → ℝ) (gaussianReal 0 1) (gaussianReal 0 1) :=
    ⟨measurable_id.aemeasurable, Measure.map_id⟩
  have hε0 : HasLaw (fun x : ℝ ↦ 2 * x) (gaussianReal 0 ⟨(2 : ℝ) ^ 2, sq_nonneg 2⟩)
      (gaussianReal 0 1) := by
    let v2 : ℝ≥0 := ⟨(2 : ℝ) ^ 2, sq_nonneg 2⟩
    change HasLaw (fun ω : ℝ ↦ 2 * id ω) (gaussianReal 0 v2) (gaussianReal 0 1)
    have hv2 : gaussianReal 0 v2 =
        gaussianReal (2 * 0) (NNReal.mk (2 ^ 2) (sq_nonneg 2) * 1) := by
      congr 1
      · norm_num
      · ext
        simp [v2]
        rfl
    rw [hv2]
    exact gaussianReal_const_mul hlaw_id 2
  have hε1 : HasLaw (id : ℝ → ℝ) (gaussianReal 0 ⟨(1 : ℝ) ^ 2, sq_nonneg 1⟩)
      (gaussianReal 0 1) := by
    have hv : (⟨(1 : ℝ) ^ 2, sq_nonneg 1⟩ : NNReal) = 1 := by
      ext
      norm_num
    rw [hv]
    exact hlaw_id
  have hε : ∀ k : Fin 2, HasLaw ((![fun x : ℝ ↦ 2 * x, id] : Fin 2 → ℝ → ℝ) k)
      (gaussianReal 0 ⟨((![2, 1] : Fin 2 → ℝ) k) ^ 2, sq_nonneg ((![2, 1] : Fin 2 → ℝ) k)⟩)
      (gaussianReal 0 1) := by
    intro k
    fin_cases k
    · exact hε0
    · exact hε1
  have hσ_nn : ∀ k : Fin 2, 0 ≤ (![2, 1] : Fin 2 → ℝ) k := by
    intro k
    fin_cases k <;> norm_num
  exact ⟨hε, integral_exp_add_lt_of_eq_score_of_std_lt ![0, 0] ![2, 1] hσ_nn
    ![fun x ↦ 2 * x, id] hε (i := 0) (j := 1) rfl (by norm_num)⟩

/-- **Non-vacuity witness for V-path linearity**: on `(ℝ, gaussianReal 0 1)` with softmax attention
weights `a = Finset.univ.softmax ![1, 0]` and unbiased noisy values `Vhat x i j = V i j + x`,
`a` forms a genuine probability simplex vector and the expected V-path output equals the exact
output `∑ i, a i * V i j`. -/
theorem vPath_linear_witness (V : Fin 2 → Fin 2 → ℝ) (j : Fin 2) :
    let μ : Measure ℝ := gaussianReal 0 1
    let a : Fin 2 → ℝ := (Finset.univ : Finset (Fin 2)).softmax ![1, 0]
    let Vhat : ℝ → Fin 2 → Fin 2 → ℝ := fun x i k ↦ V i k + x
    (Finset.univ : Finset (Fin 2)).IsSimplexWeightOn a ∧
      (∀ i k, ∫ x, Vhat x i k ∂μ = V i k) ∧
      ∫ x, (∑ i, a i * Vhat x i j) ∂μ = ∑ i, a i * V i j := by
  dsimp only
  have hint_id : Integrable (fun x : ℝ ↦ x) (gaussianReal 0 1) := by
    simpa only [Function.id_def] using (memLp_id_gaussianReal 1).integrable le_rfl
  have hint : ∀ i k : Fin 2, Integrable (fun x : ℝ ↦ V i k + x) (gaussianReal 0 1) :=
    fun i k ↦ (integrable_const (V i k)).add hint_id
  have hmean : ∀ i k : Fin 2, ∫ x : ℝ, (V i k + x) ∂gaussianReal 0 1 = V i k := by
    intro i k
    rw [integral_add (integrable_const (V i k)) hint_id, integral_const,
      probReal_univ, smul_eq_mul, one_mul]
    have hid : ∫ x : ℝ, x ∂gaussianReal 0 1 = 0 := integral_id_gaussianReal
    rw [hid, add_zero]
  have hv := integral_vPath_softmax_eq_sum (S := 2) (d := 2) Nat.zero_lt_two ![1, 0]
    (fun x i k ↦ V i k + x) V hint hmean j
  exact ⟨hv.1, hmean, hv.2⟩

end Witnesses

end Papers.arxiv_2607_09683
