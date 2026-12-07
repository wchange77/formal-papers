module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xabier de Juan, Santiago Mazuelas, "On the
   Optimality of the Median-of-Means Estimator under Adversarial Contamination",
   arXiv:2510.07867 (v1), https://arxiv.org/abs/2510.07867, DOI:
   https://doi.org/10.52202/085713-1138. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Exponential
public import Papers.arxiv_2510_07867.HeavyTails
public import Papers.arxiv_2510_07867.LowerBoundsCore
public import Papers.arxiv_2510_07867.LowerBoundsCdf

import PaperLib.Probability.CentralLimitTheorem.BerryEsseen.Rate
import PaperLib.Probability.Distributions.GammaMedian.BergPedersen
import PaperLib.Probability.Distributions.GammaMedian.ChenRubin
import PaperLib.Probability.ExtremeValue.OrderStatisticSpacing.Renyi
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.Distributions.Binomial
import Papers.arxiv_2510_07867.FastBerryEsseen
import TauCeti.Probability.Cdf
import TauCeti.Probability.Distributions.Bernoulli.Basic
import TauCeti.Probability.Distributions.Binomial.Basic
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.Gamma.Cdf
import TauCeti.Probability.Distributions.Gamma.Quantile

/-!
# Minimax and Sub-Exponential Lower Bounds for Median-of-Means Estimation

This module proves the adversarial Median-of-Means (MoM) lower bounds from Xabier de Juan and
Santiago Mazuelas, *"On the Optimality of the Median-of-Means Estimator under Adversarial
Contamination"* (`arXiv:2510.07867v1`, NeurIPS 2025), matching the heavy-tailed and
sub-exponential upper bounds proved in `HeavyTails.lean` and `LightTails.lean`.

## Main declarations

- `Papers.«arxiv-2510.07867».negExpOne`,
  `Papers.«arxiv-2510.07867».memSubExponentialClass_negExpOne`,
  `Papers.«arxiv-2510.07867».centeredMeanCdf_negExpOne_gamma_le`: the negative unit exponential
  distribution `-Exp(1)`, its mean `-1`, standard deviation `1`, membership in
  `MemSubExponentialClass 4`, and Gamma-median CDF upper bound at `(1 - log 2) / (2 m)`.
- `Papers.«arxiv-2510.07867».heavyTailBlockCount_eq_ceil`: regime reduction
  `heavyTailBlockCount n α δ γ = ⌈γ α n⌉₊` under the Theorem 3.4 confidence condition.
- `Papers.«arxiv-2510.07867».mom_finite_variance_lower_bound`: $\Omega(\sigma_{\mathrm{p}}
  \sqrt{\alpha})$ lower bound for heavy-tailed MoM block counts (`Theorem 3.4`).
- `Papers.«arxiv-2510.07867».mom_subexponential_lower_bound`: unconditional
  $\Omega(\sigma_{\mathrm{p}} \alpha^{2/3})$ lower bound over $\mathcal{P}_{\mathrm{SE}}$
  across all `1 ≤ k ≤ n` and `0 ≤ α < α_max` (`Theorem 4.2`).

## Source correspondence

- Theorem 3.4 (`\label{thm:tight_finite_var}`, `paper.tex:339-347`, `apendice.tex:456-490`) ->
  `heavyTailBlockCount_eq_ceil`, `mom_finite_variance_lower_bound`
- Theorem 4.2 (`\label{thm:suboptimality}`, `paper.tex:408-415`, `apendice.tex:494-549`) ->
  `negExpOne`, `memSubExponentialClass_negExpOne`, `centeredMeanCdf_negExpOne_gamma_le`,
  `mom_subexponential_lower_bound`
-/

public section

namespace Papers.arxiv_2510_07867

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory

/-! ### 1. Negative Unit Exponential Witness (`negExpOne`) -/

/-- Negative unit exponential distribution: the law of `-Y` for `Y ~ Exp(1)`. -/
noncomputable def negExpOne : Measure ℝ :=
  (expMeasure 1).map Neg.neg

lemma negExpOne_def : negExpOne = (expMeasure 1).map Neg.neg := by
  rfl

instance instIsProbabilityMeasureNegExpOne : IsProbabilityMeasure negExpOne := by
  have _ := isProbabilityMeasure_expMeasure one_pos
  rw [negExpOne_def, Measure.isProbabilityMeasure_map_iff measurable_neg.aemeasurable]
  infer_instance

private lemma memFiniteMomentClass_two_negExpOne : MemFiniteMomentClass 2 negExpOne := by
  have _ := isProbabilityMeasure_expMeasure one_pos
  refine ⟨inferInstance, by norm_num, ?_⟩
  rw [negExpOne_def, integrable_map_measure (g := fun x : ℝ ↦ |x| ^ (2 : ℝ))
    (by fun_prop) measurable_neg.aemeasurable]
  refine (TauCeti.Probability.integrable_pow_expMeasure one_pos 2).congr
    (Eventually.of_forall fun y ↦ ?_)
  dsimp [Function.comp_def]
  rw [abs_neg, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs]

/-- The negative unit exponential distribution has population mean `-1`. -/
lemma distMean_negExpOne : distMean negExpOne = -1 := by
  have _ := isProbabilityMeasure_expMeasure one_pos
  rw [distMean_def, negExpOne_def,
    integral_map measurable_neg.aemeasurable (by fun_prop), integral_neg,
    TauCeti.Probability.integral_id_expMeasure one_pos]
  norm_num

/-- The negative unit exponential distribution has population standard deviation `1`. -/
lemma distStdDev_negExpOne : distStdDev negExpOne = 1 := by
  have _ := isProbabilityMeasure_expMeasure one_pos
  have hmem_neg : MemLp (id : ℝ → ℝ) 2 negExpOne :=
    memFiniteMomentClass_two_negExpOne.memLp_two_of_two_le le_rfl
  have hmem_exp : MemLp (id : ℝ → ℝ) 2 (expMeasure 1) :=
    TauCeti.Probability.memLp_id_expMeasure one_pos
  have hmean_neg : negExpOne[id] = -1 := by
    change ∫ x : ℝ, x ∂negExpOne = -1
    rw [← distMean_def, distMean_negExpOne]
  have hmean_exp : (expMeasure 1)[id] = 1 := by
    change ∫ x : ℝ, x ∂expMeasure 1 = 1
    simp [TauCeti.Probability.integral_id_expMeasure one_pos]
  have hvar : variance id negExpOne = 1 := by
    rw [variance_eq_integral hmem_neg.aemeasurable, hmean_neg, negExpOne_def,
      integral_map measurable_neg.aemeasurable (by fun_prop)]
    have hvar_exp := variance_eq_integral hmem_exp.aemeasurable
    rw [TauCeti.Probability.variance_id_expMeasure one_pos, hmean_exp] at hvar_exp
    have hcongr : ∫ y : ℝ, (id (-y) - -1) ^ 2 ∂expMeasure 1 =
        ∫ y : ℝ, (id y - 1) ^ 2 ∂expMeasure 1 :=
      integral_congr_ae (Eventually.of_forall fun y ↦ by dsimp; ring)
    rw [hcongr, ← hvar_exp]
    norm_num
  rw [distStdDev_def, hvar, Real.sqrt_one]

private lemma factorial_le_pow_self (N : ℕ) : N.factorial ≤ N ^ N := by
  induction N with
  | zero => simp
  | succ k ih =>
    rw [Nat.factorial_succ, pow_succ']
    exact Nat.mul_le_mul_left (k + 1) (ih.trans (Nat.pow_le_pow_left (Nat.le_succ k) k))

private lemma integrable_and_integral_add_one_pow_expMeasure (N : ℕ) :
    Integrable (fun y : ℝ ↦ (y + 1) ^ N) (expMeasure 1) ∧
      ∫ y : ℝ, (y + 1) ^ N ∂expMeasure 1 ≤ 3 * (N : ℝ) ^ N := by
  have hterm_int : ∀ j ∈ Finset.range (N + 1),
      Integrable (fun y : ℝ ↦ (N.choose j : ℝ) * y ^ j) (expMeasure 1) := fun j _ ↦
    (TauCeti.Probability.integrable_pow_expMeasure one_pos j).const_mul _
  have hfun : (fun y : ℝ ↦ (y + 1) ^ N) =
      fun y : ℝ ↦ ∑ j ∈ Finset.range (N + 1), (N.choose j : ℝ) * y ^ j := by
    ext y
    rw [add_pow]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [one_pow, mul_one, mul_comm]
  refine ⟨?_, ?_⟩
  · rw [hfun]
    exact integrable_finsetSum _ hterm_int
  · rw [hfun, integral_finsetSum _ hterm_int]
    have hval : ∑ j ∈ Finset.range (N + 1), ∫ y : ℝ, (N.choose j : ℝ) * y ^ j ∂expMeasure 1 =
        (N.factorial : ℝ) * ∑ m ∈ Finset.range (N + 1), ((m.factorial : ℝ))⁻¹ := by
      have hterm_eq : ∀ j ∈ Finset.range (N + 1),
          (∫ y : ℝ, (N.choose j : ℝ) * y ^ j ∂expMeasure 1) =
            (N.factorial : ℝ) * (((N - j).factorial : ℝ))⁻¹ := fun j hj ↦ by
        have hj_le : j ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rw [integral_const_mul, TauCeti.Probability.integral_pow_expMeasure one_pos j,
          one_pow, div_one]
        have hch : (N.choose j : ℝ) * (j.factorial : ℝ) * ((N - j).factorial : ℝ) =
            (N.factorial : ℝ) := by
          exact_mod_cast Nat.choose_mul_factorial_mul_factorial hj_le
        have hpos : (0 : ℝ) < ((N - j).factorial : ℝ) :=
          Nat.cast_pos.mpr (Nat.factorial_pos _)
        field_simp [hpos.ne']
        linarith
      rw [Finset.sum_congr rfl hterm_eq, ← Finset.mul_sum]
      congr 1
      rw [← Finset.sum_range_reflect (fun m ↦ ((m.factorial : ℝ))⁻¹) (N + 1)]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_le : j ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      congr 2
    have hexp_sum : ∑ m ∈ Finset.range (N + 1), ((m.factorial : ℝ))⁻¹ ≤ 3 := by
      have hs := Real.sum_le_exp_of_nonneg (x := (1 : ℝ)) zero_le_one (N + 1)
      have hs' : ∑ m ∈ Finset.range (N + 1), ((m.factorial : ℝ))⁻¹ ≤ Real.exp 1 := by
        simpa [one_pow, one_div] using hs
      exact hs'.trans Real.exp_one_lt_three.le
    have hfac : (N.factorial : ℝ) ≤ (N : ℝ) ^ N := by
      exact_mod_cast factorial_le_pow_self N
    rw [hval]
    calc
      (N.factorial : ℝ) * ∑ m ∈ Finset.range (N + 1), ((m.factorial : ℝ))⁻¹
          ≤ (N.factorial : ℝ) * 3 :=
        mul_le_mul_of_nonneg_left hexp_sum (Nat.cast_nonneg _)
      _ ≤ (N : ℝ) ^ N * 3 := mul_le_mul_of_nonneg_right hfac (by norm_num)
      _ = 3 * (N : ℝ) ^ N := by ring

private lemma memSubExponentialClass_negExpOne_aux (s : ℝ) (hs : 2 ≤ s) :
    Integrable (fun x : ℝ ↦ |x - distMean negExpOne| ^ s) negExpOne ∧
      (absCentralMoment negExpOne s) ^ (1 / s) ≤ 4 * distStdDev negExpOne * s := by
  have _ := isProbabilityMeasure_expMeasure one_pos
  have hpos_ae : ∀ᵐ y ∂expMeasure 1, 0 < y := TauCeti.Probability.ae_pos_expMeasure 1
  have hs_pos : 0 < s := by linarith
  let N : ℕ := ⌈s⌉₊
  have hN2 : 2 ≤ N := by
    have hs_N : s ≤ (N : ℝ) := Nat.le_ceil s
    exact_mod_cast (by linarith : (2 : ℝ) ≤ (N : ℝ))
  have hsN : s ≤ (N : ℝ) := Nat.le_ceil s
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN_lt : (N : ℝ) < (3 / 2 : ℝ) * s := by
    have hceil := Nat.ceil_lt_add_one (by linarith : 0 ≤ s)
    dsimp [N]
    linarith
  obtain ⟨hadd_int, hadd_bd⟩ := integrable_and_integral_add_one_pow_expMeasure N
  let B : ℝ := 3 * (N : ℝ) ^ N
  have hB_pos : 0 < B := by positivity
  have hq_nn : 0 ≤ s / (N : ℝ) := div_nonneg hs_pos.le hN_pos.le
  have hq_le : s / (N : ℝ) ≤ 1 := (div_le_one hN_pos).mpr hsN
  have hrpow_le : ∀ u : ℝ, 0 ≤ u → u ^ (s / (N : ℝ)) ≤ 1 + u := fun u hu ↦ by
    rcases le_or_gt u 1 with hu1 | hu1
    · linarith [Real.rpow_le_one hu hu1 hq_nn]
    · have hle := Real.rpow_le_rpow_of_exponent_le hu1.le hq_le
      rw [Real.rpow_one] at hle
      linarith
  have hpt_ae : ∀ᵐ y ∂expMeasure 1,
      (|1 - y| ^ s / B ^ (s / (N : ℝ))) ≤ 1 + (y + 1) ^ N / B := by
    filter_upwards [hpos_ae] with y hy
    have hy0 : 0 ≤ y := hy.le
    have h1y_le : |1 - y| ≤ y + 1 := by
      rw [abs_le]
      constructor <;> linarith
    have h1yN : |1 - y| ^ N ≤ (y + 1) ^ N :=
      pow_le_pow_left₀ (abs_nonneg _) h1y_le N
    have hdiv_eq : |1 - y| ^ s / B ^ (s / (N : ℝ)) =
        (|1 - y| ^ N / B) ^ (s / (N : ℝ)) := by
      rw [Real.div_rpow (pow_nonneg (abs_nonneg _) N) hB_pos.le,
        ← Real.rpow_natCast |1 - y| N, ← Real.rpow_mul (abs_nonneg _),
        mul_div_cancel₀ _ hN_pos.ne']
    rw [hdiv_eq]
    refine (hrpow_le _ (div_nonneg (pow_nonneg (abs_nonneg _) N) hB_pos.le)).trans ?_
    have hdiv_le : |1 - y| ^ N / B ≤ (y + 1) ^ N / B :=
      div_le_div_of_nonneg_right h1yN hB_pos.le
    linarith
  have hmaj_int : Integrable (fun y : ℝ ↦ 1 + (y + 1) ^ N / B) (expMeasure 1) :=
    (integrable_const (1 : ℝ)).add (hadd_int.div_const B)
  have hscaled_int :
      Integrable (fun y : ℝ ↦ |1 - y| ^ s / B ^ (s / (N : ℝ))) (expMeasure 1) := by
    refine hmaj_int.mono' ?_ ?_
    · exact ((((continuous_const.sub continuous_id).abs.rpow_const
        fun _ ↦ Or.inr hs_pos.le).div_const _).measurable).aestronglyMeasurable
    · filter_upwards [hpt_ae] with y hy
      rw [Real.norm_of_nonneg (div_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
        (Real.rpow_nonneg hB_pos.le _))]
      exact hy
  have hy1_int : Integrable (fun y : ℝ ↦ |1 - y| ^ s) (expMeasure 1) := by
    have hm := hscaled_int.const_mul (B ^ (s / (N : ℝ)))
    refine hm.congr (Eventually.of_forall fun y ↦ ?_)
    dsimp
    rw [mul_div_cancel₀ _ (Real.rpow_pos_of_pos hB_pos _).ne']
  have hint_neg : Integrable (fun x : ℝ ↦ |x - distMean negExpOne| ^ s) negExpOne := by
    rw [distMean_negExpOne, negExpOne_def,
      integrable_map_measure (g := fun x : ℝ ↦ |x - -1| ^ s)
        ((continuous_id.sub continuous_const).abs.rpow_const
          fun _ ↦ Or.inr hs_pos.le).measurable.aestronglyMeasurable
        measurable_neg.aemeasurable]
    refine hy1_int.congr (Eventually.of_forall fun y ↦ ?_)
    dsimp [Function.comp_def]
    rw [show -y - -1 = 1 - y by ring]
  refine ⟨hint_neg, ?_⟩
  have hscaled_mono : ∫ y : ℝ, |1 - y| ^ s / B ^ (s / (N : ℝ)) ∂expMeasure 1 ≤ 2 := by
    have h1 := integral_mono_ae hscaled_int hmaj_int hpt_ae
    rw [integral_add (integrable_const _) (hadd_int.div_const B), integral_const,
      probReal_univ, one_smul] at h1
    have hdiv1 : (∫ y : ℝ, (y + 1) ^ N / B ∂expMeasure 1) ≤ 1 := by
      rw [integral_div]
      exact (div_le_one hB_pos).mpr hadd_bd
    linarith
  have hint_le : ∫ y : ℝ, |1 - y| ^ s ∂expMeasure 1 ≤ 2 * B ^ (s / (N : ℝ)) := by
    rw [integral_div] at hscaled_mono
    exact (div_le_iff₀ (Real.rpow_pos_of_pos hB_pos _)).mp hscaled_mono
  have habs_eq : absCentralMoment negExpOne s = ∫ y : ℝ, |1 - y| ^ s ∂expMeasure 1 := by
    rw [absCentralMoment_def, distMean_negExpOne, negExpOne_def,
      integral_map (f := fun x : ℝ ↦ |x - -1| ^ s) measurable_neg.aemeasurable
        ((continuous_id.sub continuous_const).abs.rpow_const
          fun _ ↦ Or.inr hs_pos.le).measurable.aestronglyMeasurable]
    exact integral_congr_ae (Eventually.of_forall fun y ↦ by
      dsimp only
      rw [show -y - -1 = 1 - y by ring])
  rw [habs_eq, distStdDev_negExpOne, mul_one]
  have hpow_le : (∫ y : ℝ, |1 - y| ^ s ∂expMeasure 1) ^ (1 / s) ≤
      2 ^ (1 / s) * B ^ (1 / (N : ℝ)) := by
    have hnn : 0 ≤ ∫ y : ℝ, |1 - y| ^ s ∂expMeasure 1 :=
      integral_nonneg fun y ↦ by positivity
    have hr := Real.rpow_le_rpow hnn hint_le (by positivity : 0 ≤ 1 / s)
    refine hr.trans_eq ?_
    rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg hB_pos.le _),
      ← Real.rpow_mul hB_pos.le,
      show s / (N : ℝ) * (1 / s) = 1 / (N : ℝ) by field_simp [hs_pos.ne']]
  have hB_root : B ^ (1 / (N : ℝ)) = (3 : ℝ) ^ (1 / (N : ℝ)) * (N : ℝ) := by
    dsimp [B]
    rw [Real.mul_rpow (by norm_num) (pow_nonneg hN_pos.le N), ← Real.rpow_natCast (N : ℝ) N,
      ← Real.rpow_mul hN_pos.le, mul_one_div_cancel hN_pos.ne', Real.rpow_one]
  have h2_le : (2 : ℝ) ^ (1 / s) ≤ Real.sqrt 2 := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (one_div_le_one_div_of_le (by norm_num) hs)
  have h3_le : (3 : ℝ) ^ (1 / (N : ℝ)) ≤ Real.sqrt 3 := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hN2))
  have hsqrt6 : Real.sqrt 2 * Real.sqrt 3 * (3 / 2 : ℝ) ≤ 4 := by
    have hsq : (Real.sqrt 2 * Real.sqrt 3 * (3 / 2 : ℝ)) ^ 2 ≤ 4 ^ 2 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    nlinarith [Real.sqrt_nonneg 2, Real.sqrt_nonneg 3]
  rw [hB_root] at hpow_le
  calc
    (∫ y : ℝ, |1 - y| ^ s ∂expMeasure 1) ^ (1 / s)
        ≤ 2 ^ (1 / s) * ((3 : ℝ) ^ (1 / (N : ℝ)) * (N : ℝ)) := hpow_le
    _ ≤ Real.sqrt 2 * (Real.sqrt 3 * ((3 / 2 : ℝ) * s)) := by
      refine mul_le_mul h2_le (mul_le_mul h3_le hN_lt.le hN_pos.le (by positivity))
        (by positivity) (Real.sqrt_nonneg 2)
    _ = (Real.sqrt 2 * Real.sqrt 3 * (3 / 2 : ℝ)) * s := by ring
    _ ≤ 4 * s := mul_le_mul_of_nonneg_right hsqrt6 hs_pos.le

/-- The negative unit exponential distribution belongs to `MemSubExponentialClass 4`. -/
theorem memSubExponentialClass_negExpOne : MemSubExponentialClass 4 negExpOne :=
  ⟨memFiniteMomentClass_two_negExpOne, by norm_num,
    fun s hs ↦ (memSubExponentialClass_negExpOne_aux s hs).1,
    fun s hs ↦ (memSubExponentialClass_negExpOne_aux s hs).2⟩

private lemma centeredMeanLaw_negExpOne_eq {m : ℕ} (hm : 1 ≤ m) :
    centeredMeanLaw negExpOne m =
      (gammaMeasure (m : ℝ) (m : ℝ)).map (fun z : ℝ ↦ 1 - z) := by
  have _ := isProbabilityMeasure_expMeasure one_pos
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hpi_neg :
      (Measure.pi fun _ : Fin m ↦ negExpOne) =
        (Measure.pi fun _ : Fin m ↦ expMeasure 1).map (fun (y : Fin m → ℝ) j ↦ -y j) := by
    rw [negExpOne_def]
    exact (Measure.pi_map_pi (μ := fun _ : Fin m ↦ expMeasure 1)
      (f := fun _ ↦ Neg.neg) fun _ ↦ measurable_neg.aemeasurable).symm
  have hcomp_fun :
      centeredBlockAvg m (distMean negExpOne) ∘ (fun (y : Fin m → ℝ) j ↦ -y j) =
        (fun z : ℝ ↦ 1 - z) ∘ ((fun u : ℝ ↦ (m : ℝ)⁻¹ * u) ∘
          (fun y : Fin m → ℝ ↦ ∑ j : Fin m, y j)) := by
    ext y
    dsimp [Function.comp_def]
    rw [centeredBlockAvg_def, distMean_negExpOne, Finset.sum_neg_distrib]
    ring
  have hm_neg_pi : Measurable (fun (y : Fin m → ℝ) j ↦ -y j) :=
    measurable_pi_iff.mpr fun j ↦ (measurable_pi_apply j).neg
  have hm_sum : Measurable (fun y : Fin m → ℝ ↦ ∑ j : Fin m, y j) := by fun_prop
  have hm_mul : Measurable (fun u : ℝ ↦ (m : ℝ)⁻¹ * u) := by fun_prop
  have hm_sub : Measurable (fun z : ℝ ↦ 1 - z) := by fun_prop
  rw [centeredMeanLaw_def, hpi_neg,
    Measure.map_map (measurable_centeredBlockAvg m (distMean negExpOne)) hm_neg_pi,
    hcomp_fun, ← Measure.map_map hm_sub (hm_mul.comp hm_sum),
    ← Measure.map_map hm_mul hm_sum,
    ProbabilityTheory.map_sum_pi_expMeasure_eq_gammaMeasure hm one_pos,
    TauCeti.Probability.gammaMeasure_map_const_mul (inv_pos.mpr hm_pos),
    one_div, inv_inv]

/-- Gamma-median CDF upper bound for `negExpOne`: for every block size `m ≥ 1`,
`centeredMeanCdf negExpOne m ((1 - log 2) / (2 * m)) ≤ 1 / 2`. -/
theorem centeredMeanCdf_negExpOne_gamma_le {m : ℕ} (hm : 1 ≤ m) :
    centeredMeanCdf negExpOne m ((1 - Real.log 2) / (2 * (m : ℝ))) ≤ 1 / 2 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hlog2_lt : Real.log 2 < 1 := by
    have h2e : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    simpa [Real.log_exp] using Real.log_lt_log zero_lt_two h2e
  have hsub_pos : 0 < 1 - Real.log 2 := sub_pos.mpr hlog2_lt
  have hq_one_le : (gammaMeasure (m : ℝ) 1).quantile (1 / 2) - (m : ℝ) ≤ Real.log 2 - 1 := by
    rw [← ProbabilityTheory.quantile_gammaMeasure_one_one_one_half]
    rcases eq_or_lt_of_le hm with rfl | hm1
    · norm_num
    · have hm_gt1 : (1 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
      exact (ProbabilityTheory.strictAntiOn_quantile_gammaMeasure_one_one_half_sub_self
        (Set.mem_Ioi.mpr zero_lt_one) (Set.mem_Ioi.mpr hm_pos) hm_gt1).le
  have hqm_le :
      (gammaMeasure (m : ℝ) (m : ℝ)).quantile (1 / 2) ≤ 1 - (1 - Real.log 2) / (m : ℝ) := by
    rw [TauCeti.Probability.quantile_gammaMeasure hm_pos hm_pos]
    have hq1_eq : (gammaMeasure (m : ℝ) 1).quantile (1 / 2) =
        TauCeti.inverseRegularizedGamma (m : ℝ) (1 / 2) := by
      rw [TauCeti.Probability.quantile_gammaMeasure hm_pos zero_lt_one, div_one]
    rw [← hq1_eq, div_le_iff₀ hm_pos]
    have hmul : (1 - (1 - Real.log 2) / (m : ℝ)) * (m : ℝ) = (m : ℝ) - (1 - Real.log 2) := by
      field_simp [hm_pos.ne']
    linarith
  set q : ℝ := (gammaMeasure (m : ℝ) (m : ℝ)).quantile (1 / 2)
  set t : ℝ := (1 - Real.log 2) / (2 * (m : ℝ))
  have ht_lt : t < 1 - q := by
    have hhalf : (1 - Real.log 2) / (2 * (m : ℝ)) < (1 - Real.log 2) / (m : ℝ) := by
      rw [div_lt_div_iff₀ (by positivity) hm_pos]
      nlinarith
    linarith
  have _ : IsProbabilityMeasure (gammaMeasure (m : ℝ) (m : ℝ)) :=
    isProbabilityMeasure_gammaMeasure hm_pos hm_pos
  have hsub_set : (fun z : ℝ ↦ 1 - z) ⁻¹' Iic t ⊆ (Iic q)ᶜ := fun z hz ↦ by
    simp only [mem_preimage, mem_Iic, mem_compl_iff, not_le] at hz ⊢
    linarith
  have hcdf_q : 1 / 2 ≤ cdf (gammaMeasure (m : ℝ) (m : ℝ)) q :=
    Measure.le_cdf_quantile (gammaMeasure (m : ℝ) (m : ℝ)) (by norm_num)
  rw [centeredMeanCdf_def, cdf_eq_real, centeredMeanLaw_negExpOne_eq hm,
    map_measureReal_apply (by fun_prop) measurableSet_Iic]
  refine (measureReal_mono hsub_set).trans ?_
  rw [measureReal_compl measurableSet_Iic, probReal_univ, ← cdf_eq_real]
  linarith

/-! ### 2. Heavy-Tail Block Count & Theorem 3.4 Lower Bound -/

/-- Under the confidence lower bound `2 exp(-(1/2 - 1/γ)^2 γ α n) ≤ δ` (with `γ > 2`),
`heavyTailBlockCount n α δ γ` reduces to `⌈γ α n⌉₊`. -/
theorem heavyTailBlockCount_eq_ceil {n : ℕ} {α δ γ : ℝ} (hγ : 2 < γ)
    (hδ_lo : 2 * Real.exp (-(1 / 2 - 1 / γ) ^ 2 * γ * α * (n : ℝ)) ≤ δ) :
    heavyTailBlockCount n α δ γ = ⌈γ * α * (n : ℝ)⌉₊ := by
  rw [heavyTailBlockCount_def, max_eq_right_iff]
  have hδ0 : 0 < δ := lt_of_lt_of_le (by positivity) hδ_lo
  have hdiv : 2 / δ ≤ Real.exp ((1 / 2 - 1 / γ) ^ 2 * γ * α * (n : ℝ)) := by
    rw [div_le_iff₀ hδ0]
    have hmul := mul_le_mul_of_nonneg_right hδ_lo
      (Real.exp_pos ((1 / 2 - 1 / γ) ^ 2 * γ * α * (n : ℝ))).le
    have hsimp : 2 * Real.exp (-(1 / 2 - 1 / γ) ^ 2 * γ * α * (n : ℝ)) *
        Real.exp ((1 / 2 - 1 / γ) ^ 2 * γ * α * (n : ℝ)) = 2 := by
      rw [mul_assoc, ← Real.exp_add]
      have hz : -(1 / 2 - 1 / γ) ^ 2 * γ * α * (n : ℝ) +
          (1 / 2 - 1 / γ) ^ 2 * γ * α * (n : ℝ) = 0 := by ring
      rw [hz, Real.exp_zero, mul_one]
    linarith
  have hlog : Real.log (2 / δ) ≤ (1 / 2 - 1 / γ) ^ 2 * γ * α * (n : ℝ) := by
    simpa [Real.log_exp] using Real.log_le_log (div_pos zero_lt_two hδ0) hdiv
  have hden : 0 < (1 / 2 - 1 / γ) ^ 2 := by
    have hsub : 0 < 1 / 2 - 1 / γ :=
      sub_pos.mpr (one_div_lt_one_div_of_lt (by norm_num : (0 : ℝ) < 2) hγ)
    exact sq_pos_of_pos hsub
  exact Nat.ceil_mono ((div_le_iff₀ hden).mpr (by linarith))

private lemma stdNormalCdf_le_one_half_add {t : ℝ} (ht : 0 ≤ t) :
    stdNormalCdf t ≤ 1 / 2 + t := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · rw [stdNormalCdf_zero]; linarith
  · have hderiv : ∀ x : ℝ, HasDerivAt (cdf (gaussianReal 0 1)) (gaussianPDFReal 0 1 x) x :=
      fun x ↦ TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero x
    obtain ⟨ξ, _, hξ⟩ := exists_hasDerivAt_eq_slope (cdf (gaussianReal 0 1))
      (gaussianPDFReal 0 1) ht_pos (fun x _ ↦ (hderiv x).continuousAt.continuousWithinAt)
      (fun x _ ↦ hderiv x)
    have hpdf_le : gaussianPDFReal 0 1 ξ ≤ 1 := by
      rw [gaussianPDFReal_def]
      simp only [NNReal.coe_one, mul_one, sub_zero]
      have h2pi : (1 : ℝ) ≤ Real.sqrt (2 * Real.pi) := by
        rw [← Real.sqrt_one]
        exact Real.sqrt_le_sqrt (by linarith [Real.pi_gt_three])
      have hinv : (Real.sqrt (2 * Real.pi))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h2pi
      have hexp : Real.exp (-ξ ^ 2 / 2) ≤ 1 :=
        Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by nlinarith) zero_le_two)
      nlinarith [Real.exp_pos (-ξ ^ 2 / 2)]
    rw [TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero, sub_zero, eq_div_iff ht_pos.ne']
      at hξ
    rw [stdNormalCdf_def]
    linarith [mul_le_mul_of_nonneg_right hpdf_le ht_pos.le]

private lemma integrable_abs_sub_cube_of_memFiniteThree {p : Measure ℝ}
    (hp : MemFiniteMomentClass 3 p) :
    Integrable (fun x : ℝ ↦ |x - distMean p| ^ (3 : ℕ)) p := by
  have _ := hp.isProb
  let b : ℝ := |distMean p|
  have hmaj : Integrable (fun x : ℝ ↦ 4 * (|x| ^ (3 : ℝ) + b ^ 3)) p :=
    (hp.integrable_abs_rpow.add (integrable_const (b ^ 3))).const_mul 4
  refine hmaj.mono' (by fun_prop) (Eventually.of_forall fun x ↦ ?_)
  have hnn : 0 ≤ |x - distMean p| ^ (3 : ℕ) := pow_nonneg (abs_nonneg _) 3
  have htri : |x - distMean p| ≤ |x| + b := by simpa [b] using abs_sub x (distMean p)
  have hcube_tri : |x - distMean p| ^ (3 : ℕ) ≤ (|x| + b) ^ 3 :=
    pow_le_pow_left₀ (abs_nonneg _) htri 3
  have h4 : (|x| + b) ^ 3 ≤ 4 * (|x| ^ 3 + b ^ 3) := by
    have hdiff : 4 * (|x| ^ 3 + b ^ 3) - (|x| + b) ^ 3 =
        3 * (|x| - b) ^ 2 * (|x| + b) := by ring
    have hprod : 0 ≤ 3 * (|x| - b) ^ 2 * (|x| + b) :=
      mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))
        (add_nonneg (abs_nonneg x) (abs_nonneg _))
    linarith
  have hcast : |x| ^ (3 : ℕ) = |x| ^ (3 : ℝ) := by
    rw [← Real.rpow_natCast]; norm_num
  rw [Real.norm_of_nonneg hnn, ← hcast]
  exact hcube_tri.trans h4

private lemma one_le_mul_of_heavyTail_exp {γ α δ : ℝ} {n : ℕ} (hγ2 : 2 < γ) (hγ5 : γ ≤ 5 / 2)
    (hδ_lo : 2 * Real.exp (-(1 / 2 - 1 / γ) ^ 2 * γ * α * (n : ℝ)) ≤ δ) (hδ_le : δ ≤ 1) :
    1 ≤ α * (n : ℝ) := by
  have hγ_pos : 0 < γ := by linarith
  have hexp_half : Real.exp (-(1 / 2 - 1 / γ) ^ 2 * γ * α * (n : ℝ)) ≤ 1 / 2 := by linarith
  have hhalf_lt_exp : (1 / 2 : ℝ) < Real.exp (-(1 / 2 : ℝ)) := by
    have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 < (2 : ℝ) ^ 2 := by
      rw [← Real.exp_nat_mul]; norm_num; linarith [Real.exp_one_lt_d9]
    have hexp_lt2 : Real.exp (1 / 2 : ℝ) < 2 := by nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_lt_one_div_of_lt (Real.exp_pos _) hexp_lt2
  have harg : (1 / 2 : ℝ) < (1 / 2 - 1 / γ) ^ 2 * γ * (α * (n : ℝ)) := by
    have hlt := Real.exp_lt_exp.mp (hexp_half.trans_lt hhalf_lt_exp)
    linarith
  have hinv_ge : (2 / 5 : ℝ) ≤ 1 / γ :=
    (show (2 / 5 : ℝ) = 1 / (5 / 2) by norm_num) ▸ one_div_le_one_div_of_le hγ_pos hγ5
  have hinv_lt : 1 / γ < 1 / 2 := one_div_lt_one_div_of_lt (by norm_num) hγ2
  have hcoeff_pos : 0 < (1 / 2 - 1 / γ) ^ 2 * γ := by positivity
  have hcoeff_le : (1 / 2 - 1 / γ) ^ 2 * γ ≤ 1 / 40 := by nlinarith
  have hαn_pos : 0 < α * (n : ℝ) := by nlinarith
  nlinarith

/-- Finite-variance Median-of-Means lower bound (`Theorem 3.4`): for `2 < γ ≤ 5 / 2` and third
central-moment ratio bound `absCentralMoment p 3 ≤ K * distStdDev p ^ 3`, choosing the heavy-tail
block count `k = heavyTailBlockCount n α δ γ` forces `|medianOfMeans - distMean p| ≥ C σ_p √α`
with constant probability `p₀ > 0` for all `α < α_max` and
`2 exp(-(1/2 - 1/γ)^2 γ α n) ≤ δ ≤ 1`. -/
theorem mom_finite_variance_lower_bound {γ K : ℝ} (hγ2 : 2 < γ) (hγ5 : γ ≤ 5 / 2) (hK : 0 < K) :
    ∃ p₀ > 0, ∃ C > 0, ∃ α_max > 0,
      ∀ {n k : ℕ} [NeZero k], 1 ≤ n →
        ∀ {α δ : ℝ}, α < α_max →
          2 * Real.exp (-(1 / 2 - 1 / γ) ^ 2 * γ * α * (n : ℝ)) ≤ δ → δ ≤ 1 →
          k = heavyTailBlockCount n α δ γ →
          ∀ {blocks : Fin k → Finset (Fin n)}, IsDisjointBlockFamily blocks →
          ∀ {p : Measure ℝ}, MemFiniteMomentClass 3 p →
          absCentralMoment p 3 ≤ K * distStdDev p ^ 3 →
        ∃ (P : Measure (UniformAttackSpace n ⌊α * (n : ℝ)⌋₊))
          (Xstar X : Fin n → UniformAttackSpace n ⌊α * (n : ℝ)⌋₊ → ℝ),
          IsProbabilityMeasure P ∧
          IsAlphaContaminated p α Xstar X P ∧
          p₀ ≤ P.real {ω | C * distStdDev p * Real.sqrt α ≤
            |medianOfMeans blocks (X · ω) - distMean p|} := by
  obtain ⟨p₀_raw, hp₀_raw_pos, hlb⟩ := mom_lower_bound_of_cdf_le (C₁ := 12) (by norm_num)
  have hγ_pos : 0 < γ := by linarith
  let p₀ : ℝ := min p₀_raw 1
  let C : ℝ := 1 / (96 * Real.sqrt γ)
  let α_max : ℝ := min (1 / (2 * γ)) (1 / ((54 * 96 * K * γ) ^ 2 * γ))
  refine ⟨p₀, lt_min hp₀_raw_pos zero_lt_one, C, by positivity, α_max, by positivity, ?_⟩
  intro n k _ hn α δ hα_max hδ_lo hδ_le hk blocks hblocks p hp hskew
  have _ : IsProbabilityMeasure p := hp.isProb
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hαn_ge : 1 ≤ α * (n : ℝ) := one_le_mul_of_heavyTail_exp hγ2 hγ5 hδ_lo hδ_le
  have hα_ge : 1 / (n : ℝ) ≤ α := by rwa [div_le_iff₀ hn_pos]
  have hα_pos : 0 < α := lt_of_lt_of_le (by positivity) hα_ge
  have hα_half_γ : α < 1 / (2 * γ) := lt_of_lt_of_le hα_max (min_le_left _ _)
  have hα_sq_bound : α < 1 / ((54 * 96 * K * γ) ^ 2 * γ) :=
    lt_of_lt_of_le hα_max (min_le_right _ _)
  have hk_eq : k = ⌈γ * α * (n : ℝ)⌉₊ := hk.trans (heavyTailBlockCount_eq_ceil hγ2 hδ_lo)
  have hkn : k ≤ n := by
    rw [hk_eq, Nat.ceil_le]
    have hγα1 : γ * α ≤ 1 := by
      have h1 : γ * α < 1 / 2 := by
        rw [← lt_div_iff₀' hγ_pos, div_div]
        exact hα_half_γ
      linarith
    nlinarith
  have h2αn : 2 * α * (n : ℝ) < (k : ℝ) := by
    have hle : γ * α * (n : ℝ) ≤ (k : ℝ) := by rw [hk_eq]; exact Nat.le_ceil _
    have hlt : 2 * α * (n : ℝ) < γ * α * (n : ℝ) := by nlinarith [mul_pos hα_pos hn_pos]
    linarith
  have hs_le : ⌊α * (n : ℝ)⌋₊ ≤ n := by
    have : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hkn
    exact_mod_cast (show (⌊α * (n : ℝ)⌋₊ : ℝ) < (n : ℝ) by
      linarith [Nat.floor_le (by positivity : 0 ≤ α * (n : ℝ))]).le
  rcases eq_or_lt_of_le (distStdDev_nonneg p) with hσ0 | hσ_pos
  · refine ⟨uniformAttackMeasure p n ⌊α * (n : ℝ)⌋₊, cleanEvalLB,
      fun j ω ↦ attackShiftSample 0 ω j,
      isProbabilityMeasure_uniformAttackMeasure p hs_le,
      isAlphaContaminated_attackShiftSample p hs_le (Nat.floor_le (by positivity)) 0, ?_⟩
    have huniv : {ω : UniformAttackSpace n ⌊α * (n : ℝ)⌋₊ |
        C * distStdDev p * Real.sqrt α ≤
          |medianOfMeans blocks (fun j ↦ attackShiftSample 0 ω j) - distMean p|} = Set.univ := by
      ext ω
      simp [← hσ0]
    have _ := isProbabilityMeasure_uniformAttackMeasure p hs_le
    rw [huniv, probReal_univ]
    exact min_le_right p₀_raw 1
  · let m : ℕ := n / k
    have hk_pos : 1 ≤ k := NeZero.one_le
    have hm1 : 1 ≤ m := Nat.div_pos hkn hk_pos
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
    have hkm_le : (k : ℝ) * (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.mul_div_le n k
    have hk_ge : γ * α * (n : ℝ) ≤ (k : ℝ) := by rw [hk_eq]; exact Nat.le_ceil _
    have hk_le : (k : ℝ) ≤ 2 * γ * α * (n : ℝ) := by
      have hγαn_gt : 2 < γ * α * (n : ℝ) := by nlinarith
      have hk_lt : (k : ℝ) < γ * α * (n : ℝ) + 1 := by
        rw [hk_eq]; exact Nat.ceil_lt_add_one (by positivity)
      linarith
    have hm_le : (m : ℝ) ≤ 1 / (γ * α) := by
      rw [le_div_iff₀ (mul_pos hγ_pos hα_pos)]
      calc
        (m : ℝ) * (γ * α) = (γ * α * (n : ℝ)) * (m : ℝ) / (n : ℝ) := by
          field_simp [hn_pos.ne']
        _ ≤ (k : ℝ) * (m : ℝ) / (n : ℝ) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hk_ge hm_pos.le) hn_pos.le
        _ ≤ (n : ℝ) / (n : ℝ) := div_le_div_of_nonneg_right hkm_le hn_pos.le
        _ = 1 := div_self hn_pos.ne'
    have hm_ge : 1 / (4 * γ * α) ≤ (m : ℝ) := by
      have hlt_n : (n : ℝ) < 2 * ((k : ℝ) * (m : ℝ)) := by
        have h1 : n < m * k + k := Nat.lt_div_mul_add hk_pos
        have h2 : m * k + k ≤ 2 * (k * m) := by nlinarith
        exact_mod_cast h1.trans_le h2
      have hn_lt : (n : ℝ) < 4 * γ * α * (n : ℝ) * (m : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_right hk_le hm_pos.le
        nlinarith
      rw [div_le_iff₀ (by positivity)]
      have hdiv : 1 < 4 * γ * α * (m : ℝ) := by
        by_contra hle; push Not at hle
        nlinarith [mul_le_mul_of_nonneg_right hle hn_pos.le]
      linarith
    have hαm_ge : 1 / (4 * γ) ≤ α * (m : ℝ) := by
      have := mul_le_mul_of_nonneg_left hm_ge hα_pos.le
      refine le_trans ?_ this
      field_simp [hγ_pos.ne', hα_pos.ne']
      exact le_rfl
    have hαm_le : α * (m : ℝ) ≤ 1 / γ := by
      have := mul_le_mul_of_nonneg_left hm_le hα_pos.le
      refine this.trans ?_
      field_simp [hγ_pos.ne', hα_pos.ne']
      exact le_rfl
    let t : ℝ := C * distStdDev p * Real.sqrt α
    have ht_pos : 0 < t := by dsimp [t]; positivity
    let u : ℝ := C * Real.sqrt (α * (m : ℝ))
    have hu_nn : 0 ≤ u := by dsimp [u]; positivity
    have ht_eq : distStdDev p * u / Real.sqrt (m : ℝ) = t := by
      dsimp [t, u]
      rw [Real.sqrt_mul hα_pos.le]
      field_simp [(Real.sqrt_pos.mpr hm_pos).ne']
    have hint3 : Integrable (fun x : ℝ ↦ |x - distMean p| ^ (3 : ℕ)) p :=
      integrable_abs_sub_cube_of_memFiniteThree hp
    have hbe := normalApproxGap_le_berryEsseen (hp.memLp_two_of_two_le (by norm_num))
      hint3 hσ_pos hm1
    have hgap_le : normalApproxGap p m ≤ 27 * K / Real.sqrt (m : ℝ) := by
      refine hbe.trans ?_
      have hdiv : 27 * absCentralMoment p 3 / (distStdDev p ^ 3 * Real.sqrt (m : ℝ)) ≤
          27 * (K * distStdDev p ^ 3) / (distStdDev p ^ 3 * Real.sqrt (m : ℝ)) := by
        gcongr
      refine hdiv.trans_eq ?_
      field_simp [(pow_pos hσ_pos 3).ne', (Real.sqrt_pos.mpr hm_pos).ne']
    have hu_le : u ≤ α * (m : ℝ) / 24 := by
      have hsqrt_le : Real.sqrt (α * (m : ℝ)) ≤ 1 / Real.sqrt γ := by
        rw [← Real.sqrt_one, ← Real.sqrt_div zero_le_one]
        exact Real.sqrt_le_sqrt hαm_le
      have h1 : u ≤ C * (1 / Real.sqrt γ) :=
        mul_le_mul_of_nonneg_left hsqrt_le (by positivity)
      have h2 : C * (1 / Real.sqrt γ) = 1 / (96 * γ) := by
        dsimp [C]
        rw [one_div_mul_one_div, mul_assoc 96 (Real.sqrt γ) (Real.sqrt γ),
          Real.mul_self_sqrt hγ_pos.le]
      have h3 : 1 / (96 * γ) ≤ α * (m : ℝ) / 24 := by
        calc
          1 / (96 * γ) = (1 / (4 * γ)) / 24 := by ring
          _ ≤ α * (m : ℝ) / 24 := div_le_div_of_nonneg_right hαm_ge (by norm_num)
      linarith
    have hbe_le : 27 * K / Real.sqrt (m : ℝ) ≤ α * (m : ℝ) / 24 := by
      have hinv_m : 1 / Real.sqrt (m : ℝ) ≤ 2 * Real.sqrt (γ * α) := by
        rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * Real.sqrt (γ * α)),
          ← Real.sqrt_one, ← Real.sqrt_div zero_le_one]
        refine Real.sqrt_le_sqrt ?_
        rw [mul_pow, Real.sq_sqrt (by positivity), show (2 : ℝ) ^ 2 = 4 by norm_num,
          div_le_iff₀ hm_pos]
        calc
          (1 : ℝ) = (4 * γ * α) * (1 / (4 * γ * α)) := by
            field_simp [hγ_pos.ne', hα_pos.ne']
          _ ≤ (4 * γ * α) * (m : ℝ) := mul_le_mul_of_nonneg_left hm_ge (by positivity)
          _ = 4 * (γ * α) * (m : ℝ) := by ring
      have hsqrt_γα : Real.sqrt (γ * α) < 1 / (54 * 96 * K * γ) := by
        rw [← Real.sqrt_sq (by positivity : 0 ≤ 1 / (54 * 96 * K * γ))]
        refine Real.sqrt_lt_sqrt (by positivity) ?_
        rw [div_pow, one_pow, lt_div_iff₀ (by positivity)]
        have hlt :=
          mul_lt_mul_of_pos_right hα_sq_bound (by positivity : 0 < (54 * 96 * K * γ) ^ 2 * γ)
        rw [one_div_mul_cancel (by positivity)] at hlt
        nlinarith
      calc
        27 * K / Real.sqrt (m : ℝ) = 27 * K * (1 / Real.sqrt (m : ℝ)) := by ring
        _ ≤ 27 * K * (2 * Real.sqrt (γ * α)) := mul_le_mul_of_nonneg_left hinv_m (by positivity)
        _ = 54 * K * Real.sqrt (γ * α) := by ring
        _ ≤ 54 * K * (1 / (54 * 96 * K * γ)) :=
          mul_le_mul_of_nonneg_left hsqrt_γα.le (by positivity)
        _ = (1 / (4 * γ)) / 24 := by field_simp [hK.ne', hγ_pos.ne']; ring
        _ ≤ α * (m : ℝ) / 24 := div_le_div_of_nonneg_right hαm_ge (by norm_num)
    have hcdf_le : centeredMeanCdf p m t ≤ 1 / 2 + α * (m : ℝ) / 12 := by
      have habs := abs_centeredMeanCdf_sub_stdNormalCdf_le_normalApproxGap p m u
      rw [ht_eq] at habs
      have h1 : centeredMeanCdf p m t ≤ stdNormalCdf u + normalApproxGap p m := by
        linarith [(abs_le.mp habs).2]
      have h2 := stdNormalCdf_le_one_half_add hu_nn
      linarith
    obtain ⟨P, Xstar, X, hP_prob, hcont, hprob⟩ :=
      hlb hn hkn hα_ge h2αn p hp.integrable_id hblocks ht_pos hcdf_le
    exact ⟨P, Xstar, X, hP_prob, hcont, (min_le_left p₀_raw 1).trans hprob⟩

/-! ### 3. Theorem 4.2 Sub-Exponential Lower Bound -/

private lemma le_binomial_real_Iic_near_half_berryEsseen :
    ∃ p_bin > 0, ∀ (k : ℕ) [NeZero k] (q : unitInterval),
      (1 / 2 : ℝ) ≤ (q : ℝ) →
      (q : ℝ) ≤ 1 / 2 + 1 / (24 * Real.sqrt (k : ℝ)) →
      p_bin ≤ Bin(k, q).real (Set.Iic ((k - 1) / 2)) := by
  let p_small : ℝ := (11 / 24 : ℝ) ^ 100000
  let p_bin : ℝ := min p_small (1 / 5 : ℝ)
  have hp_small_pos : 0 < p_small := by positivity
  refine ⟨p_bin, lt_min hp_small_pos (by norm_num), ?_⟩
  intro k _ q hq_lo hq_hi
  have hk_pos : 1 ≤ k := NeZero.pos k
  have hkR_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk_pos
  have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt (k : ℝ) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hk_pos)
  have hq_le_1324 : (q : ℝ) ≤ 13 / 24 := by
    have hdiv : 1 / (24 * Real.sqrt (k : ℝ)) ≤ 1 / 24 :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    linarith
  have h1q_ge : 11 / 24 ≤ 1 - (q : ℝ) := by linarith
  rcases le_or_gt k 100000 with hk_small | hk_large
  · have hzero_mem : (0 : ℕ) ∈ Set.Iic ((k - 1) / 2) := Nat.zero_le _
    have hmono : Bin(k, q).real {0} ≤ Bin(k, q).real (Set.Iic ((k - 1) / 2)) :=
      measureReal_mono (Set.singleton_subset_iff.mpr hzero_mem)
    rw [binomial_real_zero] at hmono
    have hpow1 : (11 / 24 : ℝ) ^ k ≤ (1 - (q : ℝ)) ^ k :=
      pow_le_pow_left₀ (by norm_num) h1q_ge k
    have hpow2 : p_small ≤ (11 / 24 : ℝ) ^ k :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hk_small
    exact (min_le_left p_small (1 / 5)).trans (hpow2.trans (hpow1.trans hmono))
  · let P_B : Measure (Fin k → ℕ) := Measure.pi fun _ : Fin k ↦ Ber((1 : ℕ), 0, q)
    have hsum_law : HasLaw (fun ω : Fin k → ℕ ↦ ∑ j : Fin k, ω j) Bin(k, q) P_B := by
      have hind_pi : iIndepFun (fun (j : Fin k) (ω : Fin k → ℕ) ↦ ω j) P_B :=
        iIndepFun_pi fun _ ↦ aemeasurable_id
      have hlaw_pi : ∀ j : Fin k, HasLaw (fun ω : Fin k → ℕ ↦ ω j) Ber((1 : ℕ), 0, q) P_B :=
        fun j ↦ (measurePreserving_eval (fun _ : Fin k ↦ Ber((1 : ℕ), 0, q)) j).hasLaw
      simpa [Fintype.card_fin] using TauCeti.Probability.iIndepFun.hasLaw_sum_bernoulli
        hind_pi hlaw_pi
    have hmeas_sum : Measurable (fun ω : Fin k → ℕ ↦ ∑ j : Fin k, ω j) := Measurable.of_discrete
    have hbin_eq : Bin(k, q).real (Set.Iic ((k - 1) / 2)) =
        P_B.real {ω : Fin k → ℕ | ∑ j : Fin k, ω j ≤ (k - 1) / 2} := by
      rw [← hsum_law.map_eq, map_measureReal_apply hmeas_sum MeasurableSet.of_discrete]
      rfl
    let Y : ℕ → (Fin k → ℕ) → ℝ := fun j ω ↦
      if h : j < k then ((ω ⟨j, h⟩ : ℕ) : ℝ) - (q : ℝ) else 0
    have hY_eq : ∀ {j : ℕ} (hj : j < k),
        Y j = fun ω : Fin k → ℕ ↦ ((ω ⟨j, hj⟩ : ℕ) : ℝ) - (q : ℝ) := fun hj ↦
      funext fun _ ↦ dite_eq_left_of_eq_true (eq_true hj)
    have hY_meas : ∀ j < k, AEMeasurable (Y j) P_B := fun j hj ↦ by
      rw [hY_eq hj]; exact Measurable.of_discrete.aemeasurable
    have hind_Y : iIndepFun ((Finset.range k).restrict Y) P_B := by
      let emb : Finset.range k → Fin k := fun j ↦ ⟨j.1, Finset.mem_range.mp j.2⟩
      have hemb_inj : Function.Injective emb :=
        fun a b hab ↦ Subtype.ext (Fin.mk.inj_iff.mp hab)
      have hind1 := ((iIndepFun_pi (μ := fun _ : Fin k ↦ Ber((1 : ℕ), 0, q))
        fun _ ↦ aemeasurable_id).precomp hemb_inj).comp
        (fun _ (u : ℕ) ↦ (u : ℝ) - (q : ℝ)) (fun _ ↦ Measurable.of_discrete)
      refine hind1.congr fun j ↦ Eventually.of_forall fun ω ↦ ?_
      simp [emb, hY_eq (Finset.mem_range.mp j.2)]
    have hmp_eval : ∀ i : Fin k,
        MeasurePreserving (fun ω : Fin k → ℕ ↦ ω i) P_B Ber((1 : ℕ), 0, q) :=
      fun i ↦ measurePreserving_eval (fun _ : Fin k ↦ Ber((1 : ℕ), 0, q)) i
    have hY_int : ∀ (j : ℕ) (hj : j < k) (g : ℕ → ℝ),
        Integrable (fun ω : Fin k → ℕ ↦ g (ω ⟨j, hj⟩)) P_B ∧
          ∫ ω : Fin k → ℕ, g (ω ⟨j, hj⟩) ∂P_B =
            (q : ℝ) * g 1 + (1 - (q : ℝ)) * g 0 := fun j hj g ↦ by
      have hg_int : Integrable g Ber((1 : ℕ), 0, q) := integrable_bernoulliMeasure 1 0 q g
      have hcomp_int : Integrable (fun ω : Fin k → ℕ ↦ g (ω ⟨j, hj⟩)) P_B :=
        (integrable_map_measure Measurable.of_discrete.aestronglyMeasurable
          Measurable.of_discrete.aemeasurable).mp (by rwa [(hmp_eval ⟨j, hj⟩).map_eq])
      refine ⟨hcomp_int, ?_⟩
      have hint_map := integral_map (μ := P_B)
        (Measurable.of_discrete (f := fun ω : Fin k → ℕ ↦ ω ⟨j, hj⟩)).aemeasurable
        (Measurable.of_discrete (f := g)).aestronglyMeasurable
      rw [(hmp_eval ⟨j, hj⟩).map_eq, integral_bernoulliMeasure] at hint_map
      simpa [smul_eq_mul] using hint_map.symm
    have hY_mean : ∀ j < k, ∫ ω : Fin k → ℕ, Y j ω ∂P_B = 0 := fun j hj ↦ by
      rw [hY_eq hj, (hY_int j hj fun u ↦ (u : ℝ) - (q : ℝ)).2]
      norm_num; ring
    let v : ℝ := (q : ℝ) * (1 - (q : ℝ))
    have hY_var : ∀ j < k, ∫ ω : Fin k → ℕ, Y j ω ^ 2 ∂P_B = v := fun j hj ↦ by
      rw [hY_eq hj, show (fun ω : Fin k → ℕ ↦ (((ω ⟨j, hj⟩ : ℕ) : ℝ) - (q : ℝ)) ^ 2) =
        fun ω ↦ (fun u : ℕ ↦ ((u : ℝ) - (q : ℝ)) ^ 2) (ω ⟨j, hj⟩) from rfl,
        (hY_int j hj fun u ↦ ((u : ℝ) - (q : ℝ)) ^ 2).2]
      dsimp [v]; norm_num; ring
    have hY_int3 : ∀ j < k, Integrable (fun ω : Fin k → ℕ ↦ |Y j ω| ^ 3) P_B := fun j hj ↦ by
      rw [hY_eq hj]
      exact (hY_int j hj fun u ↦ |((u : ℝ) - (q : ℝ))| ^ 3).1
    have hY_cube_le : ∀ j < k, ∫ ω : Fin k → ℕ, |Y j ω| ^ 3 ∂P_B ≤ v := fun j hj ↦ by
      rw [hY_eq hj, show (fun ω : Fin k → ℕ ↦ |((ω ⟨j, hj⟩ : ℕ) : ℝ) - (q : ℝ)| ^ 3) =
        fun ω ↦ (fun u : ℕ ↦ |((u : ℝ) - (q : ℝ))| ^ 3) (ω ⟨j, hj⟩) from rfl,
        (hY_int j hj fun u ↦ |((u : ℝ) - (q : ℝ))| ^ 3).2]
      have hq0 : 0 ≤ (q : ℝ) := q.2.1
      have h1q0 : 0 ≤ 1 - (q : ℝ) := sub_nonneg.mpr q.2.2
      rw [Nat.cast_one, Nat.cast_zero, zero_sub, abs_neg, abs_of_nonneg h1q0, abs_of_nonneg hq0]
      have h1q_pow : (1 - (q : ℝ)) ^ 3 ≤ (1 - (q : ℝ)) ^ 2 := by nlinarith
      have hq_pow : (q : ℝ) ^ 3 ≤ (q : ℝ) ^ 2 := by nlinarith
      dsimp [v]
      nlinarith
    have hv_ge : (11 / 24 : ℝ) ^ 2 ≤ v := by
      have hdiff : ((q : ℝ) - 1 / 2) ^ 2 ≤ (1 / 24 : ℝ) ^ 2 := by nlinarith
      have hid : v = 1 / 4 - ((q : ℝ) - 1 / 2) ^ 2 := by dsimp [v]; ring
      linarith
    have hv_pos : 0 < v := lt_of_lt_of_le (by norm_num) hv_ge
    let B : ℝ := ∑ j ∈ Finset.range k, ∫ ω : Fin k → ℕ, Y j ω ^ 2 ∂P_B
    have hB_eq : B = (k : ℝ) * v := by
      dsimp [B]
      rw [Finset.sum_congr rfl fun j hj ↦ hY_var j (Finset.mem_range.mp hj),
        Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hB_pos : 0 < B := by rw [hB_eq]; exact mul_pos hkR_pos hv_pos
    have hsqrtB_ge : (11 / 24 : ℝ) * Real.sqrt (k : ℝ) ≤ Real.sqrt B := by
      rw [hB_eq, Real.sqrt_mul hkR_pos.le, mul_comm (11 / 24 : ℝ)]
      refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 11 / 24)]
      exact Real.sqrt_le_sqrt hv_ge
    have hsqrt_k_gt : (316 : ℝ) < Real.sqrt (k : ℝ) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 316)]
      exact Real.sqrt_lt_sqrt (by positivity) (by exact_mod_cast (by omega : 316 ^ 2 < k))
    have hsqrtB_gt : (11 / 24 : ℝ) * 316 < Real.sqrt B := by nlinarith
    let x : ℝ := ((((k - 1) / 2 : ℕ) : ℝ) - (k : ℝ) * (q : ℝ)) / Real.sqrt B
    have hbe := ProbabilityTheory.abs_measureReal_sum_le_sub_cdf_gaussianReal_le
      hY_meas hind_Y hY_int3 hY_mean hB_pos x
    have hset_eq :
        {ω : Fin k → ℕ | ∑ j : Fin k, ω j ≤ (k - 1) / 2} =
          {ω : Fin k → ℕ | (Real.sqrt B)⁻¹ * ∑ j ∈ Finset.range k, Y j ω ≤ x} := by
      ext ω
      simp only [Set.mem_ofPred_eq]
      have hsum_eq : ∑ j ∈ Finset.range k, Y j ω =
          (∑ j : Fin k, (ω j : ℝ)) - (k : ℝ) * (q : ℝ) := by
        rw [← Fin.sum_univ_eq_sum_range (fun j ↦ Y j ω)]
        simp_rw [show ∀ j : Fin k, Y (j : ℕ) ω = (ω j : ℝ) - (q : ℝ) from
          fun j ↦ by simp [hY_eq j.2]]
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
      rw [hsum_eq]
      have hiff_nat : ∑ j : Fin k, ω j ≤ (k - 1) / 2 ↔
          (∑ j : Fin k, (ω j : ℝ)) ≤ (((k - 1) / 2 : ℕ) : ℝ) := by
        rw [← Nat.cast_sum]
        exact_mod_cast Iff.rfl
      rw [hiff_nat]
      dsimp [x]
      rw [inv_mul_eq_div, div_le_div_iff_of_pos_right (Real.sqrt_pos.mpr hB_pos)]
      constructor <;> intro h <;> linarith
    have hx_ge : -(1 / 10 : ℝ) ≤ x := by
      have hk_div : (k : ℝ) / 2 - 1 ≤ (((k - 1) / 2 : ℕ) : ℝ) := by
        have : (k : ℝ) ≤ 2 * (((k - 1) / 2 : ℕ) : ℝ) + 2 := by
          exact_mod_cast (show k ≤ 2 * ((k - 1) / 2) + 2 by omega)
        linarith
      have hkq_le : (k : ℝ) * (q : ℝ) ≤ (k : ℝ) / 2 + Real.sqrt (k : ℝ) / 24 := by
        have hmul := mul_le_mul_of_nonneg_left hq_hi hkR_pos.le
        refine hmul.trans_eq ?_
        have hsqrt_k_ne : Real.sqrt (k : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hkR_pos).ne'
        have hsq : Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ) = (k : ℝ) :=
          Real.mul_self_sqrt hkR_pos.le
        field_simp [hsqrt_k_ne]
        nlinarith [hsq]
      have hnum_ge : -(1 + Real.sqrt (k : ℝ) / 24) ≤
          (((k - 1) / 2 : ℕ) : ℝ) - (k : ℝ) * (q : ℝ) := by linarith
      have hdiv_ge : -(1 + Real.sqrt (k : ℝ) / 24) / ((11 / 24 : ℝ) * Real.sqrt (k : ℝ)) ≤
          -(1 + Real.sqrt (k : ℝ) / 24) / Real.sqrt B := by
        rw [neg_div, neg_div, neg_le_neg_iff]
        exact div_le_div_of_nonneg_left (by positivity) (by positivity) hsqrtB_ge
      have hx1 : -(1 + Real.sqrt (k : ℝ) / 24) / Real.sqrt B ≤ x :=
        div_le_div_of_nonneg_right hnum_ge (Real.sqrt_pos.mpr hB_pos).le
      have hlin : -(1 / 10 : ℝ) ≤
          -(1 + Real.sqrt (k : ℝ) / 24) / ((11 / 24 : ℝ) * Real.sqrt (k : ℝ)) := by
        rw [neg_div, le_neg, div_le_iff₀ (by positivity)]
        nlinarith [hsqrt_k_gt]
      linarith
    have hnorm_ge : (2 / 5 : ℝ) ≤ cdf (gaussianReal 0 1) x := by
      have hmono := monotone_cdf (gaussianReal 0 1) hx_ge
      have hneg := TauCeti.Probability.cdf_gaussianReal_zero_one_neg (1 / 10 : ℝ)
      have hstd := stdNormalCdf_le_one_half_add (by norm_num : (0 : ℝ) ≤ 1 / 10)
      rw [stdNormalCdf_def] at hstd
      linarith
    have herr_le : 27 * B ^ (-(3 / 2 : ℝ)) * (∑ j ∈ Finset.range k, ∫ ω, |Y j ω| ^ 3 ∂P_B) ≤
        1 / 5 := by
      have hsum_cube : ∑ j ∈ Finset.range k, ∫ ω, |Y j ω| ^ 3 ∂P_B ≤ B := by
        rw [hB_eq]
        calc
          ∑ j ∈ Finset.range k, ∫ ω, |Y j ω| ^ 3 ∂P_B
              ≤ ∑ _j ∈ Finset.range k, v :=
            Finset.sum_le_sum fun j hj ↦ hY_cube_le j (Finset.mem_range.mp hj)
          _ = (k : ℝ) * v := by simp
      have hB_rpow : B ^ (-(3 / 2 : ℝ)) * B = 1 / Real.sqrt B := by
        rw [Real.rpow_neg hB_pos.le, Real.sqrt_eq_rpow]
        have hhalf : B ^ (3 / 2 : ℝ) = B ^ (1 / 2 : ℝ) * B := by
          have h1 : B ^ (1 / 2 : ℝ) * B ^ (1 : ℝ) = B ^ (1 / 2 + 1 : ℝ) :=
            (Real.rpow_add hB_pos (1 / 2) 1).symm
          rw [Real.rpow_one] at h1
          rw [h1]
          congr 1; norm_num
        rw [hhalf]
        field_simp [hB_pos.ne', (Real.rpow_pos_of_pos hB_pos (1 / 2)).ne']
      calc
        27 * B ^ (-(3 / 2 : ℝ)) * (∑ j ∈ Finset.range k, ∫ ω, |Y j ω| ^ 3 ∂P_B)
            ≤ 27 * B ^ (-(3 / 2 : ℝ)) * B :=
          mul_le_mul_of_nonneg_left hsum_cube (by positivity)
        _ = 27 / Real.sqrt B := by rw [mul_assoc, hB_rpow]; ring
        _ ≤ 27 / ((11 / 24 : ℝ) * 316) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) hsqrtB_gt.le
        _ ≤ 1 / 5 := by norm_num
    rw [hbin_eq, hset_eq]
    have hlow : (1 / 5 : ℝ) ≤
        P_B.real {ω | (Real.sqrt B)⁻¹ * ∑ j ∈ Finset.range k, Y j ω ≤ x} := by
      linarith [(abs_le.mp hbe).1]
    exact (min_le_right p_small (1 / 5)).trans hlow

private lemma centeredMeanCdf_negExpOne_subexp_le {m : ℕ} (hm1 : 1 ≤ m) {α C : ℝ}
    (hα_pos : 0 < α) (hC0 : 0 < C) (hC_upper : C ≤ 1 / 48)
    (hgamma : (m : ℝ) ≤ (48 * (729 * 4 ^ 3)) ^ (2 / 3 : ℝ) / α ^ (2 / 3 : ℝ) →
      centeredMeanCdf negExpOne m (C * α ^ (2 / 3 : ℝ)) ≤ 1 / 2) :
    centeredMeanCdf negExpOne m (C * α ^ (2 / 3 : ℝ)) ≤ 1 / 2 + α * (m : ℝ) / 12 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
  let C_BE : ℝ := 729 * 4 ^ 3
  let K₀ : ℝ := (48 * C_BE) ^ (2 / 3 : ℝ)
  have hK₀_ge : (36 : ℝ) ^ 2 ≤ K₀ := by
    have h36 : ((36 : ℝ) ^ 3) ^ (2 / 3 : ℝ) ≤ (48 * C_BE) ^ (2 / 3 : ℝ) :=
      Real.rpow_le_rpow (by positivity) (by dsimp [C_BE]; norm_num) (by norm_num)
    have hpow : ((36 : ℝ) ^ 3) ^ (2 / 3 : ℝ) = (36 : ℝ) ^ 2 := by
      rw [← Real.rpow_natCast (36 : ℝ) 3, ← Real.rpow_mul (by norm_num)]
      norm_num
    rwa [hpow] at h36
  have hK₀_pos : 0 < K₀ := lt_of_lt_of_le (by norm_num) hK₀_ge
  rcases le_or_gt (m : ℝ) (K₀ / α ^ (2 / 3 : ℝ)) with hm_small | hm_large
  · have h0 : 0 ≤ α * (m : ℝ) / 12 := by positivity
    linarith [hgamma hm_small]
  · have hK₀_m : K₀ < (m : ℝ) * α ^ (2 / 3 : ℝ) :=
      (div_lt_iff₀ (Real.rpow_pos_of_pos hα_pos _)).mp hm_large
    have hK₀_pow : 48 * C_BE < (m : ℝ) ^ (3 / 2 : ℝ) * α := by
      have hr := Real.rpow_lt_rpow (by positivity) hK₀_m (by norm_num : (0 : ℝ) < 3 / 2)
      rw [Real.mul_rpow hm_pos.le (Real.rpow_nonneg hα_pos.le _),
        ← Real.rpow_mul (by positivity : 0 ≤ 48 * C_BE), ← Real.rpow_mul hα_pos.le,
        show (2 / 3 : ℝ) * (3 / 2 : ℝ) = 1 by norm_num] at hr
      simp only [Real.rpow_one] at hr
      exact hr
    have hm32 : (m : ℝ) ^ (3 / 2 : ℝ) = (m : ℝ) * Real.sqrt (m : ℝ) := by
      rw [Real.sqrt_eq_rpow]
      conv_lhs =>
        rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hm_pos, Real.rpow_one]
    rw [hm32] at hK₀_pow
    have hBE_le : C_BE / Real.sqrt (m : ℝ) ≤ α * (m : ℝ) / 48 := by
      rw [div_le_iff₀ (Real.sqrt_pos.mpr hm_pos)]
      linarith
    let u : ℝ := C * α ^ (2 / 3 : ℝ) * Real.sqrt (m : ℝ)
    have hu_nn : 0 ≤ u := by dsimp [u]; positivity
    have hsqrt_K₀ : Real.sqrt K₀ < Real.sqrt (m : ℝ) * α ^ (1 / 3 : ℝ) := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt (m : ℝ) * α ^ (1 / 3 : ℝ))]
      refine Real.sqrt_lt_sqrt hK₀_pos.le ?_
      rw [mul_pow, Real.sq_sqrt hm_pos.le, ← Real.rpow_natCast (α ^ (1 / 3 : ℝ)) 2,
        ← Real.rpow_mul hα_pos.le]
      norm_num
      exact hK₀_m
    have hK₀_ge1 : (1 : ℝ) ≤ Real.sqrt K₀ := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith [hK₀_ge])
    have hu_le : u ≤ α * (m : ℝ) / 48 := by
      have hprod : α ^ (2 / 3 : ℝ) * Real.sqrt (m : ℝ) ≤ α * (m : ℝ) := by
        have heq : α * (m : ℝ) = (α ^ (2 / 3 : ℝ) * Real.sqrt (m : ℝ)) *
            (Real.sqrt (m : ℝ) * α ^ (1 / 3 : ℝ)) := by
          have hα1 : α ^ (2 / 3 : ℝ) * α ^ (1 / 3 : ℝ) = α := by
            rw [← Real.rpow_add hα_pos]; norm_num
          rw [show (α ^ (2 / 3 : ℝ) * Real.sqrt (m : ℝ)) *
              (Real.sqrt (m : ℝ) * α ^ (1 / 3 : ℝ)) =
              (α ^ (2 / 3 : ℝ) * α ^ (1 / 3 : ℝ)) *
                (Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ)) by ring,
            hα1, Real.mul_self_sqrt hm_pos.le]
        have hgt1 : 1 ≤ Real.sqrt (m : ℝ) * α ^ (1 / 3 : ℝ) := hK₀_ge1.trans hsqrt_K₀.le
        nlinarith [mul_nonneg (Real.rpow_nonneg hα_pos.le (2 / 3 : ℝ))
          (Real.sqrt_nonneg (m : ℝ))]
      dsimp [u]
      calc
        C * α ^ (2 / 3 : ℝ) * Real.sqrt (m : ℝ)
            = C * (α ^ (2 / 3 : ℝ) * Real.sqrt (m : ℝ)) := by ring
        _ ≤ (1 / 48) * (α ^ (2 / 3 : ℝ) * Real.sqrt (m : ℝ)) :=
          mul_le_mul_of_nonneg_right hC_upper (by positivity)
        _ ≤ (1 / 48) * (α * (m : ℝ)) := mul_le_mul_of_nonneg_left hprod (by norm_num)
        _ = α * (m : ℝ) / 48 := by ring
    have hgap := normalApproxGap_le_of_memSubExponentialClass memSubExponentialClass_negExpOne
      (by rw [distStdDev_negExpOne]; norm_num) hm1
    have habs := abs_centeredMeanCdf_sub_stdNormalCdf_le_normalApproxGap negExpOne m u
    have hu_eq : distStdDev negExpOne * u / Real.sqrt (m : ℝ) = C * α ^ (2 / 3 : ℝ) := by
      rw [distStdDev_negExpOne, one_mul]
      dsimp [u]
      field_simp [(Real.sqrt_pos.mpr hm_pos).ne']
    rw [hu_eq] at habs
    have hstd := stdNormalCdf_le_one_half_add hu_nn
    have h1 : centeredMeanCdf negExpOne m (C * α ^ (2 / 3 : ℝ)) ≤
        stdNormalCdf u + normalApproxGap negExpOne m := by
      linarith [(abs_le.mp habs).2]
    have hgap' : normalApproxGap negExpOne m ≤ C_BE / Real.sqrt (m : ℝ) := hgap
    linarith

private lemma mom_subexponential_case_deterministic {n k : ℕ} [NeZero k] (hn : 1 ≤ n) (hk : k ≤ n)
    {α : ℝ} (hα_ge : 1 / (n : ℝ) ≤ α) (hk2α : (k : ℝ) ≤ 2 * α * (n : ℝ))
    {blocks : Fin k → Finset (Fin n)} (hblocks : IsDisjointBlockFamily blocks)
    {C : ℝ} (hC0 : 0 < C) (hC_upper : C ≤ 1 / 48)
    (hgamma : ∀ {m : ℕ}, 1 ≤ m →
      (m : ℝ) ≤ (48 * (729 * 4 ^ 3)) ^ (2 / 3 : ℝ) / α ^ (2 / 3 : ℝ) →
      centeredMeanCdf negExpOne m (C * α ^ (2 / 3 : ℝ)) ≤ 1 / 2) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (Xstar X : Fin n → Ω → ℝ),
      IsAlphaContaminated negExpOne α Xstar X P ∧
      (1 / 4 : ℝ) ≤ P.real {ω | C * distStdDev negExpOne * α ^ (2 / 3 : ℝ) ≤
        |medianOfMeans blocks (X · ω) - distMean negExpOne|} := by
  classical
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hα_pos : 0 < α := lt_of_lt_of_le (by positivity) hα_ge
  let m : ℕ := n / k
  have hk_pos : 1 ≤ k := NeZero.one_le
  have hm1 : 1 ≤ m := Nat.div_pos hk hk_pos
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
  let t : ℝ := C * α ^ (2 / 3 : ℝ)
  have ht_pos : 0 < t := by dsimp [t]; positivity
  let s : ℕ := min k ⌊α * (n : ℝ)⌋₊
  have hs_le_k : s ≤ k := min_le_left _ _
  have hs_le_αn : (s : ℝ) ≤ α * (n : ℝ) :=
    (Nat.cast_le.mpr (min_le_right k ⌊α * (n : ℝ)⌋₊)).trans (Nat.floor_le (by positivity))
  have hrep_exists : ∀ i : Fin k, ∃ j : Fin n, j ∈ blocks i := fun i ↦
    Finset.card_pos.mp (by rw [hblocks.card_eq i]; exact hm1)
  let rep : Fin k → Fin n := fun i ↦ Classical.choose (hrep_exists i)
  have hrep_mem : ∀ i : Fin k, rep i ∈ blocks i := fun i ↦ Classical.choose_spec (hrep_exists i)
  let S₀ : Finset (Fin n) := (Finset.univ.filter fun i : Fin k ↦ (i : ℕ) < s).image rep
  have hS₀_card : (S₀.card : ℝ) ≤ α * (n : ℝ) := by
    have hle1 : S₀.card ≤ (Finset.univ.filter fun i : Fin k ↦ (i : ℕ) < s).card :=
      Finset.card_image_le
    have hle2 : (Finset.univ.filter fun i : Fin k ↦ (i : ℕ) < s).card ≤ s := by
      have hinj : (Finset.univ.filter fun i : Fin k ↦ (i : ℕ) < s).card =
          ((Finset.univ.filter fun i : Fin k ↦ (i : ℕ) < s).image Fin.val).card :=
        (Finset.card_image_of_injective _ Fin.val_injective).symm
      rw [hinj]
      calc
        ((Finset.univ.filter fun i : Fin k ↦ (i : ℕ) < s).image Fin.val).card
            ≤ (Finset.range s).card := Finset.card_le_card (fun u hu ↦ by
              rcases Finset.mem_image.mp hu with ⟨i, hi, rfl⟩
              exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
        _ = s := Finset.card_range s
    have hle_s : (S₀.card : ℝ) ≤ (s : ℝ) := by exact_mod_cast hle1.trans hle2
    exact hle_s.trans hs_le_αn
  let P : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ negExpOne
  let shift : ℝ := (m : ℝ) * (|distMean negExpOne| + t + 1) + 1
  have hshift_nn : 0 ≤ shift := by dsimp [shift]; positivity
  let Xstar : Fin n → (Fin n → ℝ) → ℝ := fun j ω ↦ ω j
  let X : Fin n → (Fin n → ℝ) → ℝ :=
    fun j ω ↦ if j ∈ S₀ then (∑ l : Fin n, |ω l|) + shift else ω j
  have hcont : IsAlphaContaminated negExpOne α Xstar X P := by
    refine ⟨iIndepFun_pi fun _ ↦ aemeasurable_id,
      fun j ↦ (measurePreserving_eval (fun _ : Fin n ↦ negExpOne) j).hasLaw,
      fun j ↦ Measurable.ite (MeasurableSet.const _) (by fun_prop) (measurable_pi_apply j),
      fun ω ↦ ?_⟩
    rw [isSampleAlphaContaminated_iff_card_ne_le]
    have hsub : (Finset.univ.filter fun j : Fin n ↦ X j ω ≠ Xstar j ω) ⊆ S₀ := fun j hj ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, X, Xstar] at hj
      by_contra hnot
      simp [hnot] at hj
    have hle : ((Finset.univ.filter fun j : Fin n ↦ X j ω ≠ Xstar j ω).card : ℝ) ≤
        (S₀.card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    exact hle.trans hS₀_card
  have hX_ge : ∀ (ω : Fin n → ℝ) (j : Fin n), ω j ≤ X j ω := fun ω j ↦ by
    dsimp [X]
    split_ifs
    · linarith [le_abs_self (ω j),
        Finset.single_le_sum (fun l _ ↦ abs_nonneg (ω l)) (Finset.mem_univ j)]
    · exact le_rfl
  have hU_shift : (m : ℝ) * (distMean negExpOne + t) < shift := by
    have h1 : distMean negExpOne + t ≤ |distMean negExpOne| + t := by
      linarith [le_abs_self (distMean negExpOne)]
    have h2 : (m : ℝ) * (distMean negExpOne + t) ≤ (m : ℝ) * (|distMean negExpOne| + t) :=
      mul_le_mul_of_nonneg_left h1 hm_pos.le
    dsimp [shift]
    nlinarith
  have hhit_block : ∀ (i : Fin k) (_ : (i : ℕ) < s) (ω : Fin n → ℝ),
      distMean negExpOne + t < blockSampleMean (blocks i) (X · ω) := fun i hi ω ↦ by
    let j₀ := rep i
    have hj₀B : j₀ ∈ blocks i := hrep_mem i
    have hj₀S : j₀ ∈ S₀ :=
      Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, rfl⟩
    have hrest : -(∑ j ∈ (blocks i).erase j₀, |ω j|) ≤
        ∑ j ∈ (blocks i).erase j₀, X j ω := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_le_sum fun j _ ↦ (neg_abs_le (ω j)).trans (hX_ge ω j)
    have herase_le : ∑ j ∈ (blocks i).erase j₀, |ω j| ≤ ∑ l : Fin n, |ω l| :=
      Finset.sum_le_univ_sum_of_nonneg fun l ↦ abs_nonneg (ω l)
    have hsum_ge : shift ≤ ∑ j ∈ blocks i, X j ω := by
      rw [← Finset.add_sum_erase (blocks i) _ hj₀B]
      have hXj₀ : X j₀ ω = (∑ l : Fin n, |ω l|) + shift := by simp [X, hj₀S]
      linarith
    rw [blockSampleMean_def, hblocks.card_eq i, inv_mul_eq_div, lt_div_iff₀ hm_pos, mul_comm]
    exact hU_shift.trans_le hsum_ge
  refine ⟨Fin n → ℝ, inferInstance, P, inferInstance, Xstar, X, hcont, ?_⟩
  rw [distStdDev_negExpOne, mul_one]
  rcases eq_or_lt_of_le hs_le_k with hsk | hsk_lt
  · have hall : ∀ ω : Fin n → ℝ,
        t ≤ |medianOfMeans blocks (X · ω) - distMean negExpOne| := fun ω ↦ by
      have hgt : distMean negExpOne + t < medianOfMeans blocks (X · ω) := by
        rw [medianOfMeans_def]
        by_contra hle; push Not at hle
        rw [TauCeti.orderStatistic_le_iff, val_momMedianIndex] at hle
        have hemp : (Finset.univ.filter fun i : Fin k ↦
            blockSampleMean (blocks i) (X · ω) ≤ distMean negExpOne + t) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro i hi
          have his : (i : ℕ) < s := hsk.symm ▸ i.2
          exact not_lt_of_ge (Finset.mem_filter.mp hi).2 (hhit_block i his ω)
        rw [hemp, Finset.card_empty] at hle
        omega
      exact (le_sub_iff_add_le'.mpr hgt.le).trans (le_abs_self _)
    have huniv : {ω : Fin n → ℝ |
        t ≤ |medianOfMeans blocks (X · ω) - distMean negExpOne|} = Set.univ := by
      ext ω; simp [hall ω]
    rw [huniv, probReal_univ]
    norm_num
  · have hs_eq : s = ⌊α * (n : ℝ)⌋₊ := by
      dsimp [s] at hsk_lt ⊢
      omega
    have hk_lt_2s1 : k < 2 * (s + 1) := by
      have hlt : α * (n : ℝ) < (s : ℝ) + 1 := by rw [hs_eq]; exact Nat.lt_floor_add_one _
      have hkR : (k : ℝ) < 2 * ((s : ℝ) + 1) := by linarith
      exact_mod_cast hkR
    have hks_le : k - s ≤ (k - 1) / 2 + 1 := by omega
    let i₀ : Fin k := ⟨s, hsk_lt⟩
    have hsub_ev : {ω : Fin n → ℝ | distMean negExpOne + t < blockSampleMean (blocks i₀) ω} ⊆
        {ω : Fin n → ℝ | t ≤ |medianOfMeans blocks (X · ω) - distMean negExpOne|} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq] at hω ⊢
      have hi₀_post : ¬(blockSampleMean (blocks i₀) (X · ω) ≤ distMean negExpOne + t) := by
        have hmono : blockSampleMean (blocks i₀) ω ≤ blockSampleMean (blocks i₀) (X · ω) := by
          rw [blockSampleMean_def, blockSampleMean_def]
          exact mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun j _ ↦ hX_ge ω j) (by positivity)
        linarith
      let postLe := Finset.univ.filter fun i : Fin k ↦
        blockSampleMean (blocks i) (X · ω) ≤ distMean negExpOne + t
      let highIdx := (Finset.univ.filter fun i : Fin k ↦ s ≤ (i : ℕ)).erase i₀
      have hpost_sub : postLe ⊆ highIdx := fun i hi ↦ by
        have hnot_lt : ¬((i : ℕ) < s) := fun hlt ↦
          not_lt_of_ge (Finset.mem_filter.mp hi).2 (hhit_block i hlt ω)
        have hne : i ≠ i₀ := fun heq ↦ hi₀_post (heq ▸ (Finset.mem_filter.mp hi).2)
        exact Finset.mem_erase.mpr ⟨hne, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩⟩
      have hi₀_mem : i₀ ∈ Finset.univ.filter fun i : Fin k ↦ s ≤ (i : ℕ) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩
      have hhigh_card : (Finset.univ.filter fun i : Fin k ↦ s ≤ (i : ℕ)).card = k - s := by
        have hinj : (Finset.univ.filter fun i : Fin k ↦ s ≤ (i : ℕ)).card =
            ((Finset.univ.filter fun i : Fin k ↦ s ≤ (i : ℕ)).image Fin.val).card :=
          (Finset.card_image_of_injective _ Fin.val_injective).symm
        rw [hinj, show (Finset.univ.filter fun i : Fin k ↦ s ≤ (i : ℕ)).image Fin.val =
            Finset.Ico s k by
          ext u
          simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_Ico]
          constructor
          · rintro ⟨i, hi, rfl⟩; exact ⟨hi, i.2⟩
          · rintro ⟨hsu, huk⟩; exact ⟨⟨u, huk⟩, hsu, rfl⟩,
          Nat.card_Ico]
      have hpost_card : postLe.card ≤ (k - 1) / 2 := by
        have h1 : postLe.card ≤ highIdx.card := Finset.card_le_card hpost_sub
        have h2 : highIdx.card = (Finset.univ.filter fun i : Fin k ↦ s ≤ (i : ℕ)).card - 1 :=
          Finset.card_erase_of_mem hi₀_mem
        omega
      have hmom_gt : distMean negExpOne + t < medianOfMeans blocks (X · ω) := by
        rw [medianOfMeans_def]
        by_contra hle; push Not at hle
        rw [TauCeti.orderStatistic_le_iff, val_momMedianIndex] at hle
        exact not_lt_of_ge hpost_card hle
      exact (le_sub_iff_add_le'.mpr hmom_gt.le).trans (le_abs_self _)
    have hprob_i₀ :
        P.real {ω : Fin n → ℝ | distMean negExpOne + t < blockSampleMean (blocks i₀) ω} =
          1 - centeredMeanCdf negExpOne m t := by
      have hmp : MeasurePreserving (fun ω : Fin n → ℝ ↦ blockSampleMean (blocks i₀) ω -
          distMean negExpOne) P (centeredMeanLaw negExpOne m) :=
        (measurePreserving_eval (fun _ : Fin k ↦ centeredMeanLaw negExpOne m) i₀).comp
          (measurePreserving_cleanBlockCenteredMeans negExpOne hblocks)
      have hset :
          {ω : Fin n → ℝ | distMean negExpOne + t < blockSampleMean (blocks i₀) ω} =
            (fun ω : Fin n → ℝ ↦
              blockSampleMean (blocks i₀) ω - distMean negExpOne) ⁻¹' Ioi t := by
        ext ω
        simp only [Set.mem_ofPred_eq, mem_preimage, mem_Ioi]
        constructor <;> intro h <;> linarith
      rw [hset, hmp.measureReal_preimage measurableSet_Ioi.nullMeasurableSet,
        Measure.measureReal_Ioi_eq_one_sub_cdf, centeredMeanCdf_def]
    have hαn_lt_k : α * (n : ℝ) < (k : ℝ) := by
      have h1 : α * (n : ℝ) < (s : ℝ) + 1 := by rw [hs_eq]; exact Nat.lt_floor_add_one _
      have h2 : s + 1 ≤ k := hsk_lt
      have h2R : (s : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast h2
      linarith
    have hαm_lt : α * (m : ℝ) < 1 := by
      have hkm : (k : ℝ) * (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.mul_div_le n k
      have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk_pos
      calc
        α * (m : ℝ) ≤ α * ((n : ℝ) / (k : ℝ)) := by
          gcongr; rw [le_div_iff₀ hkR, mul_comm]; exact hkm
        _ = (α * (n : ℝ)) / (k : ℝ) := by ring
        _ < 1 := (div_lt_one hkR).mpr hαn_lt_k
    have hcdf_le : centeredMeanCdf negExpOne m t ≤ 3 / 4 := by
      have h1 := centeredMeanCdf_negExpOne_subexp_le hm1 hα_pos hC0 hC_upper (hgamma hm1)
      linarith [hαm_lt]
    have hprob_le := measureReal_mono (μ := P) hsub_ev
    rw [hprob_i₀] at hprob_le
    linarith

private lemma mom_subexponential_case_sublinear {n k : ℕ} [NeZero k] (hn : 1 ≤ n) (hk : k ≤ n)
    {α : ℝ} (hα_pos : 0 < α) (hαn_lt : α * (n : ℝ) < 1)
    {blocks : Fin k → Finset (Fin n)} (hblocks : IsDisjointBlockFamily blocks)
    {C p_bin : ℝ} (hC0 : 0 < C) (hC_upper : C ≤ 1 / 48) (_hp_bin0 : 0 < p_bin)
    (hp_bin_thm : ∀ (k' : ℕ) [NeZero k'] (q : unitInterval),
      (1 / 2 : ℝ) ≤ (q : ℝ) →
      (q : ℝ) ≤ 1 / 2 + 1 / (24 * Real.sqrt (k' : ℝ)) →
      p_bin ≤ Bin(k', q).real (Set.Iic ((k' - 1) / 2)))
    (hgamma : ∀ {m : ℕ}, 1 ≤ m →
      (m : ℝ) ≤ (48 * (729 * 4 ^ 3)) ^ (2 / 3 : ℝ) / α ^ (2 / 3 : ℝ) →
      centeredMeanCdf negExpOne m (C * α ^ (2 / 3 : ℝ)) ≤ 1 / 2) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (Xstar X : Fin n → Ω → ℝ),
      IsAlphaContaminated negExpOne α Xstar X P ∧
      min (1 / 16 : ℝ) p_bin ≤ P.real {ω | C * distStdDev negExpOne * α ^ (2 / 3 : ℝ) ≤
        |medianOfMeans blocks (X · ω) - distMean negExpOne|} := by
  have _ := isProbabilityMeasure_expMeasure one_pos
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hk_pos : 1 ≤ k := NeZero.one_le
  have hkR_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk_pos
  let m : ℕ := n / k
  have hm1 : 1 ≤ m := Nat.div_pos hk hk_pos
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
  let t : ℝ := C * α ^ (2 / 3 : ℝ)
  have ht_pos : 0 < t := by dsimp [t]; positivity
  let C_BE : ℝ := 729 * 4 ^ 3
  let K₀ : ℝ := (48 * C_BE) ^ (2 / 3 : ℝ)
  rcases le_or_gt (m : ℝ) (K₀ / α ^ (2 / 3 : ℝ)) with hm_small | hm_large
  · have hcdf_le : centeredMeanCdf negExpOne m t ≤ 1 / 2 + 1 / (4 * (k : ℝ)) := by
      have h0 : 0 ≤ 1 / (4 * (k : ℝ)) := by positivity
      linarith [hgamma hm1 hm_small]
    have hmom := uniformAttackMeasure_mom_ge_of_clean_cdf_le (p := negExpOne) (n := n) (k := k)
      (s := 0) (Nat.zero_le n) hblocks (shift := 0) le_rfl hcdf_le
    refine ⟨UniformAttackSpace n 0, inferInstance, uniformAttackMeasure negExpOne n 0,
      isProbabilityMeasure_uniformAttackMeasure negExpOne (Nat.zero_le n), cleanEvalLB,
      fun j ω ↦ attackShiftSample 0 ω j,
      isAlphaContaminated_attackShiftSample negExpOne (Nat.zero_le n)
        (by simp only [Nat.cast_zero]; positivity) 0, ?_⟩
    rw [distStdDev_negExpOne, mul_one]
    exact (min_le_left (1 / 16 : ℝ) p_bin).trans hmom
  · have hα_lt_inv_n : α < 1 / (n : ℝ) := (lt_div_iff₀ hn_pos).mpr hαn_lt
    have hα_lt_one : α < 1 :=
      lt_of_lt_of_le hα_lt_inv_n ((div_le_one hn_pos).mpr (by exact_mod_cast hn))
    have hK₀_m : K₀ < (m : ℝ) * α ^ (2 / 3 : ℝ) :=
      (div_lt_iff₀ (Real.rpow_pos_of_pos hα_pos _)).mp hm_large
    have hK₀_lt_n : K₀ < (m : ℝ) * (1 / (n : ℝ)) ^ (2 / 3 : ℝ) := by
      have hpow : α ^ (2 / 3 : ℝ) < (1 / (n : ℝ)) ^ (2 / 3 : ℝ) :=
        Real.rpow_lt_rpow hα_pos.le hα_lt_inv_n (by norm_num)
      exact hK₀_m.trans (mul_lt_mul_of_pos_left hpow hm_pos)
    have hK₀_pow : 48 * C_BE < (m : ℝ) ^ (3 / 2 : ℝ) / (n : ℝ) := by
      have hr := Real.rpow_lt_rpow (by positivity) hK₀_lt_n (by norm_num : (0 : ℝ) < 3 / 2)
      rw [Real.mul_rpow hm_pos.le (Real.rpow_nonneg (by positivity) _),
        ← Real.rpow_mul (by positivity : 0 ≤ 48 * C_BE),
        ← Real.rpow_mul (by positivity : 0 ≤ 1 / (n : ℝ)),
        show (2 / 3 : ℝ) * (3 / 2 : ℝ) = 1 by norm_num] at hr
      simp only [Real.rpow_one, mul_one_div] at hr
      exact hr
    have hm32 : (m : ℝ) ^ (3 / 2 : ℝ) = (m : ℝ) * Real.sqrt (m : ℝ) := by
      rw [Real.sqrt_eq_rpow]
      conv_lhs => rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hm_pos,
        Real.rpow_one]
    have hkm_le : (k : ℝ) * (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.mul_div_le n k
    have hdiv_mn : (m : ℝ) / (n : ℝ) ≤ 1 / (k : ℝ) := by
      rw [div_le_div_iff₀ hn_pos hkR_pos, one_mul, mul_comm]; exact hkm_le
    have hk_sqrtm : 48 * C_BE * (k : ℝ) < Real.sqrt (m : ℝ) := by
      have h1 : 48 * C_BE < Real.sqrt (m : ℝ) * ((m : ℝ) / (n : ℝ)) := by
        calc
          48 * C_BE < (m : ℝ) ^ (3 / 2 : ℝ) / (n : ℝ) := hK₀_pow
          _ = Real.sqrt (m : ℝ) * ((m : ℝ) / (n : ℝ)) := by rw [hm32]; ring
      have h2 : 48 * C_BE < Real.sqrt (m : ℝ) * (1 / (k : ℝ)) :=
        h1.trans_le (mul_le_mul_of_nonneg_left hdiv_mn (Real.sqrt_nonneg _))
      rw [mul_one_div, lt_div_iff₀ hkR_pos] at h2
      exact h2
    have hsqrt_k_le_k : Real.sqrt (k : ℝ) ≤ (k : ℝ) := by
      have h1 : (1 : ℝ) ≤ Real.sqrt (k : ℝ) := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hk_pos)
      nlinarith [Real.sq_sqrt hkR_pos.le]
    have hBE_le : C_BE / Real.sqrt (m : ℝ) < 1 / (48 * Real.sqrt (k : ℝ)) := by
      have h1 : C_BE / Real.sqrt (m : ℝ) < 1 / (48 * (k : ℝ)) := by
        rw [div_lt_div_iff₀ (Real.sqrt_pos.mpr hm_pos) (by positivity)]
        linarith
      have h2 : 1 / (48 * (k : ℝ)) ≤ 1 / (48 * Real.sqrt (k : ℝ)) :=
        one_div_le_one_div_of_le (by positivity) (by nlinarith)
      exact h1.trans_le h2
    let u : ℝ := C * α ^ (2 / 3 : ℝ) * Real.sqrt (m : ℝ)
    have hu_nn : 0 ≤ u := by dsimp [u]; positivity
    have hαm_lt_inv_k : α * (m : ℝ) < 1 / (k : ℝ) := by
      rw [lt_div_iff₀ hkR_pos]
      nlinarith [hαn_lt, hkm_le]
    have hu_pow6 : (α ^ (2 / 3 : ℝ) * Real.sqrt (m : ℝ)) ^ 6 < (1 / Real.sqrt (k : ℝ)) ^ 6 := by
      have hlhs : (α ^ (2 / 3 : ℝ) * Real.sqrt (m : ℝ)) ^ 6 = α * (α * (m : ℝ)) ^ 3 := by
        have hα23 : (α ^ (2 / 3 : ℝ)) ^ 6 = α ^ 4 := by
          rw [← Real.rpow_natCast (α ^ (2 / 3 : ℝ)) 6, ← Real.rpow_mul hα_pos.le]
          norm_num
        have hm6 : (Real.sqrt (m : ℝ)) ^ 6 = (m : ℝ) ^ 3 := by
          calc
            (Real.sqrt (m : ℝ)) ^ 6 = ((Real.sqrt (m : ℝ)) ^ 2) ^ 3 := by ring
            _ = (m : ℝ) ^ 3 := by rw [Real.sq_sqrt hm_pos.le]
        rw [mul_pow, hα23, hm6]; ring
      have hrhs : (1 / Real.sqrt (k : ℝ)) ^ 6 = (1 / (k : ℝ)) ^ 3 := by
        calc
          (1 / Real.sqrt (k : ℝ)) ^ 6 = ((1 / Real.sqrt (k : ℝ)) ^ 2) ^ 3 := by ring
          _ = (1 / (k : ℝ)) ^ 3 := by
            rw [div_pow, one_pow, Real.sq_sqrt hkR_pos.le]
      rw [hlhs, hrhs]
      have h3 : (α * (m : ℝ)) ^ 3 < (1 / (k : ℝ)) ^ 3 :=
        pow_lt_pow_left₀ hαm_lt_inv_k (by positivity) (by norm_num)
      calc
        α * (α * (m : ℝ)) ^ 3 < 1 * (α * (m : ℝ)) ^ 3 := by
          nlinarith [pow_pos (mul_pos hα_pos hm_pos) 3]
        _ < (1 / (k : ℝ)) ^ 3 := by linarith
    have hprod_lt : α ^ (2 / 3 : ℝ) * Real.sqrt (m : ℝ) < 1 / Real.sqrt (k : ℝ) := by
      by_contra hge; push Not at hge
      exact not_lt_of_ge (pow_le_pow_left₀ (by positivity) hge 6) hu_pow6
    have hu_le : u < 1 / (48 * Real.sqrt (k : ℝ)) := by
      calc
        u = C * (α ^ (2 / 3 : ℝ) * Real.sqrt (m : ℝ)) := by dsimp [u]; ring
        _ < C * (1 / Real.sqrt (k : ℝ)) := mul_lt_mul_of_pos_left hprod_lt hC0
        _ ≤ (1 / 48) * (1 / Real.sqrt (k : ℝ)) :=
          mul_le_mul_of_nonneg_right hC_upper (by positivity)
        _ = 1 / (48 * Real.sqrt (k : ℝ)) := by ring
    have hgap := normalApproxGap_le_of_memSubExponentialClass memSubExponentialClass_negExpOne
      (by rw [distStdDev_negExpOne]; norm_num) hm1
    have habs := abs_centeredMeanCdf_sub_stdNormalCdf_le_normalApproxGap negExpOne m u
    have hu_eq : distStdDev negExpOne * u / Real.sqrt (m : ℝ) = t := by
      rw [distStdDev_negExpOne, one_mul]
      dsimp [t, u]
      field_simp [(Real.sqrt_pos.mpr hm_pos).ne']
    rw [hu_eq] at habs
    have hstd := stdNormalCdf_le_one_half_add hu_nn
    have hcdf_lt : centeredMeanCdf negExpOne m t ≤ 1 / 2 + 1 / (24 * Real.sqrt (k : ℝ)) := by
      have h1 : centeredMeanCdf negExpOne m t ≤ stdNormalCdf u + normalApproxGap negExpOne m := by
        linarith [(abs_le.mp habs).2]
      have hgap' : normalApproxGap negExpOne m ≤ C_BE / Real.sqrt (m : ℝ) := hgap
      linarith [show 1 / (48 * Real.sqrt (k : ℝ)) + 1 / (48 * Real.sqrt (k : ℝ)) =
        1 / (24 * Real.sqrt (k : ℝ)) by ring]
    let p_cdf : unitInterval := ⟨centeredMeanCdf negExpOne m t,
      ⟨by rw [centeredMeanCdf_def]; exact cdf_nonneg _ t,
       by rw [centeredMeanCdf_def]; exact cdf_le_one _ t⟩⟩
    let P : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ negExpOne
    let Xstar : Fin n → (Fin n → ℝ) → ℝ := fun j ω ↦ ω j
    have hcont : IsAlphaContaminated negExpOne α Xstar Xstar P := by
      refine ⟨iIndepFun_pi fun _ ↦ aemeasurable_id,
        fun j ↦ (measurePreserving_eval (fun _ : Fin n ↦ negExpOne) j).hasLaw,
        fun j ↦ measurable_pi_apply j, fun _ ↦ ?_⟩
      rw [isSampleAlphaContaminated_iff_card_ne_le]
      simp only [ne_eq, not_true_eq_false, Finset.filter_false, Finset.card_empty, Nat.cast_zero]
      positivity
    refine ⟨Fin n → ℝ, inferInstance, P, inferInstance, Xstar, Xstar, hcont, ?_⟩
    rw [distStdDev_negExpOne, mul_one]
    let countLe : (Fin n → ℝ) → ℕ := fun x ↦
      (Finset.univ.filter fun i : Fin k ↦
        blockSampleMean (blocks i) x ≤ distMean negExpOne + t).card
    have hm_card : Measurable countLe :=
      measurable_card_cleanBlockMean_le blocks (distMean negExpOne + t)
    have hsub_ev : countLe ⁻¹' Set.Iic ((k - 1) / 2) ⊆
        {ω : Fin n → ℝ | t ≤ |medianOfMeans blocks (Xstar · ω) - distMean negExpOne|} := by
      intro ω hω
      have hclean_gt : distMean negExpOne + t < medianOfMeans blocks (Xstar · ω) := by
        rw [medianOfMeans_def]
        by_contra hle; push Not at hle
        rw [TauCeti.orderStatistic_le_iff, val_momMedianIndex] at hle
        exact not_lt_of_ge hω hle
      exact (le_sub_iff_add_le'.mpr hclean_gt.le).trans (le_abs_self _)
    have hprob_eq : P.real (countLe ⁻¹' Set.Iic ((k - 1) / 2)) =
        Bin(k, p_cdf).real (Set.Iic ((k - 1) / 2)) := by
      have hlaw := hasLaw_card_cleanBlockMean_le negExpOne hblocks t
      rw [← map_measureReal_apply hm_card MeasurableSet.of_discrete, hlaw.map_eq]
    refine le_trans ?_ (measureReal_mono (μ := P) hsub_ev)
    rw [hprob_eq]
    rcases le_or_gt (1 / 2 : ℝ) (p_cdf : ℝ) with hp_ge | hp_lt
    · have hp_mem : (p_cdf : ℝ) ≤ 1 / 2 + 1 / (24 * Real.sqrt (k : ℝ)) := hcdf_lt
      exact (min_le_right (1 / 16 : ℝ) p_bin).trans (hp_bin_thm k p_cdf hp_ge hp_mem)
    · let q_half : unitInterval := ⟨1 / 2, ⟨by norm_num, by norm_num⟩⟩
      have hanti :=
        binomial_real_Iic_antitone k ((k - 1) / 2) (q₁ := p_cdf) (q₂ := q_half) hp_lt.le
      have hbin_half := hp_bin_thm k q_half le_rfl
        (by dsimp [q_half]; linarith [show 0 ≤ 1 / (24 * Real.sqrt (k : ℝ)) by positivity])
      exact (min_le_right (1 / 16 : ℝ) p_bin).trans (hbin_half.trans hanti)

/-- Unconditional sub-exponential Median-of-Means lower bound (`Theorem 4.2`): there exist
`p₀, C, α_max > 0` and `p ∈ MemSubExponentialClass 4` (`p = negExpOne`, `distStdDev p = 1`) such
that for every `1 ≤ k ≤ n` and `0 ≤ α < α_max`, some adversarial `α`-contamination achieves
`|medianOfMeans - distMean p| ≥ C σ_p α^(2/3)` with probability at least `p₀`. -/
theorem mom_subexponential_lower_bound :
    ∃ p₀ > 0, ∃ C > 0, ∃ α_max > 0, ∃ p : Measure ℝ,
      MemSubExponentialClass 4 p ∧ 0 < distStdDev p ∧
      ∀ {n k : ℕ} [NeZero k], 1 ≤ n → k ≤ n →
        ∀ {α : ℝ}, 0 ≤ α → α < α_max →
        ∀ {blocks : Fin k → Finset (Fin n)}, IsDisjointBlockFamily blocks →
        ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
          (Xstar X : Fin n → Ω → ℝ),
          IsAlphaContaminated p α Xstar X P ∧
          p₀ ≤ P.real {ω | C * distStdDev p * α ^ (2 / 3 : ℝ) ≤
            |medianOfMeans blocks (X · ω) - distMean p|} := by
  have _ := isProbabilityMeasure_expMeasure one_pos
  obtain ⟨p₀_LB, hp₀_LB_pos, hlb⟩ := mom_lower_bound_of_cdf_le (C₁ := 12) (by norm_num)
  obtain ⟨p_bin, hp_bin_pos, hp_bin_thm⟩ := le_binomial_real_Iic_near_half_berryEsseen
  let C_BE : ℝ := 729 * 4 ^ 3
  let K₀ : ℝ := (48 * C_BE) ^ (2 / 3 : ℝ)
  have hK₀_ge : (36 : ℝ) ^ 2 ≤ K₀ := by
    have h36 : ((36 : ℝ) ^ 3) ^ (2 / 3 : ℝ) ≤ (48 * C_BE) ^ (2 / 3 : ℝ) :=
      Real.rpow_le_rpow (by positivity) (by dsimp [C_BE]; norm_num) (by norm_num)
    have hpow : ((36 : ℝ) ^ 3) ^ (2 / 3 : ℝ) = (36 : ℝ) ^ 2 := by
      rw [← Real.rpow_natCast (36 : ℝ) 3, ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [hpow] at h36
    exact h36
  have hK₀_pos : 0 < K₀ := lt_of_lt_of_le (by norm_num) hK₀_ge
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_lt : Real.log 2 < 1 := by
    have h2e : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    simpa [Real.log_exp] using Real.log_lt_log zero_lt_two h2e
  have h1log2_pos : 0 < 1 - Real.log 2 := sub_pos.mpr hlog2_lt
  let C : ℝ := (1 - Real.log 2) / (2 * K₀)
  have hC_pos : 0 < C := div_pos h1log2_pos (by positivity)
  have hC_upper : C ≤ 1 / 48 := by
    dsimp [C]
    rw [div_le_iff₀ (by positivity)]
    nlinarith [hK₀_ge]
  let p₀ : ℝ := min p₀_LB (min (1 / 16 : ℝ) p_bin)
  have hp₀_pos : 0 < p₀ := lt_min hp₀_LB_pos (lt_min (by norm_num) hp_bin_pos)
  have hp₀_le1 : p₀ ≤ 1 := (min_le_right _ _).trans ((min_le_left _ _).trans (by norm_num))
  refine ⟨p₀, hp₀_pos, C, hC_pos, 1, zero_lt_one, negExpOne,
    memSubExponentialClass_negExpOne, by rw [distStdDev_negExpOne]; exact zero_lt_one, ?_⟩
  intro n k _ hn hk α hα0 _hα_max blocks hblocks
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hgamma_bound : ∀ {m : ℕ} (_hm : 1 ≤ m), 0 < α →
      (m : ℝ) ≤ K₀ / α ^ (2 / 3 : ℝ) →
      centeredMeanCdf negExpOne m (C * α ^ (2 / 3 : ℝ)) ≤ 1 / 2 := by
    intro m hm hα_pos hm_le
    have ht_le : C * α ^ (2 / 3 : ℝ) ≤ (1 - Real.log 2) / (2 * (m : ℝ)) := by
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
      have hα_m : (m : ℝ) * α ^ (2 / 3 : ℝ) ≤ K₀ :=
        (le_div_iff₀ (Real.rpow_pos_of_pos hα_pos _)).mp hm_le
      calc
        C * α ^ (2 / 3 : ℝ) = (1 - Real.log 2) * (α ^ (2 / 3 : ℝ) / (2 * K₀)) := by
          dsimp [C]; ring
        _ ≤ (1 - Real.log 2) * (1 / (2 * (m : ℝ))) := by
          refine mul_le_mul_of_nonneg_left ?_ h1log2_pos.le
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          linarith
        _ = (1 - Real.log 2) / (2 * (m : ℝ)) := by ring
    rw [centeredMeanCdf_def]
    refine (monotone_cdf (centeredMeanLaw negExpOne m) ht_le).trans ?_
    rw [← centeredMeanCdf_def]
    exact centeredMeanCdf_negExpOne_gamma_le hm
  rcases eq_or_lt_of_le hα0 with rfl | hα_pos
  · let P : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ negExpOne
    let Xstar : Fin n → (Fin n → ℝ) → ℝ := fun j ω ↦ ω j
    have hcont : IsAlphaContaminated negExpOne 0 Xstar Xstar P := by
      refine ⟨iIndepFun_pi fun _ ↦ aemeasurable_id,
        fun j ↦ (measurePreserving_eval (fun _ : Fin n ↦ negExpOne) j).hasLaw,
        fun j ↦ measurable_pi_apply j, fun _ ↦ ?_⟩
      exact isSampleAlphaContaminated_zero_iff.mpr rfl
    refine ⟨Fin n → ℝ, inferInstance, P, inferInstance, Xstar, Xstar, hcont, ?_⟩
    have hz : (0 : ℝ) ^ (2 / 3 : ℝ) = 0 := Real.zero_rpow (by norm_num)
    have huniv : {ω : Fin n → ℝ | C * distStdDev negExpOne * (0 : ℝ) ^ (2 / 3 : ℝ) ≤
        |medianOfMeans blocks (Xstar · ω) - distMean negExpOne|} = Set.univ := by
      ext ω; simp [hz]
    rw [huniv, probReal_univ]
    exact hp₀_le1
  · rcases lt_or_ge α (1 / (n : ℝ)) with hα_lt | hα_ge
    · have hαn_lt : α * (n : ℝ) < 1 := (lt_div_iff₀ hn_pos).mp hα_lt
      obtain ⟨Ω, mΩ, P, hP, Xstar, X, hcont, hprob⟩ :=
        mom_subexponential_case_sublinear hn hk hα_pos hαn_lt hblocks hC_pos hC_upper hp_bin_pos
          hp_bin_thm (fun hm_ge hm_le ↦ hgamma_bound hm_ge hα_pos hm_le)
      exact ⟨Ω, mΩ, P, hP, Xstar, X, hcont, (min_le_right p₀_LB _).trans hprob⟩
    · rcases le_or_gt (k : ℝ) (2 * α * (n : ℝ)) with hk_le | h2αn
      · obtain ⟨Ω, mΩ, P, hP, Xstar, X, hcont, hprob⟩ :=
          mom_subexponential_case_deterministic hn hk hα_ge hk_le hblocks
            hC_pos hC_upper (fun hm_ge hm_le ↦ hgamma_bound hm_ge hα_pos hm_le)
        have hp₀_14 : p₀ ≤ 1 / 4 :=
          (min_le_right _ _).trans ((min_le_left _ _).trans (by norm_num))
        exact ⟨Ω, mΩ, P, hP, Xstar, X, hcont, hp₀_14.trans hprob⟩
      · let m : ℕ := n / k
        have hm1 : 1 ≤ m := Nat.div_pos hk NeZero.one_le
        let t : ℝ := C * distStdDev negExpOne * α ^ (2 / 3 : ℝ)
        have ht_pos : 0 < t := by
          dsimp [t]; rw [distStdDev_negExpOne, mul_one]; positivity
        have hcdf_le : centeredMeanCdf negExpOne m t ≤ 1 / 2 + α * (m : ℝ) / 12 := by
          dsimp [t]
          rw [distStdDev_negExpOne, mul_one]
          exact centeredMeanCdf_negExpOne_subexp_le hm1 hα_pos hC_pos hC_upper
            (hgamma_bound hm1 hα_pos)
        obtain ⟨P, Xstar, X, hP_prob, hcont, hprob⟩ :=
          hlb hn hk hα_ge h2αn negExpOne
            memSubExponentialClass_negExpOne.memFiniteTwo.integrable_id hblocks ht_pos hcdf_le
        exact ⟨UniformAttackSpace n ⌊α * (n : ℝ)⌋₊, inferInstance, P, hP_prob, Xstar, X, hcont,
          (min_le_left p₀_LB _).trans hprob⟩

end Papers.arxiv_2510_07867
