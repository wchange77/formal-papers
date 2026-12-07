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

public import Papers.arxiv_2510_07867.LowerBoundsCore

import PaperLib.Probability.Distributions.BinomialMedian
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Probability.Distributions.Binomial.Basic

/-!
# Cumulative-Distribution-Function Lower Bounds for Median-of-Means (Lemma B.2)

This module proves the binomial tail lower bounds and cumulative-distribution-function (CDF)
criteria for adversarial Median-of-Means (MoM) lower bounds from Appendix B (`Lemma B.2`) of
Xabier de Juan and Santiago Mazuelas, *"On the Optimality of the Median-of-Means Estimator under
Adversarial Contamination"* (`arXiv:2510.07867v1`, NeurIPS 2025).

## Main declarations

- `Papers.«arxiv-2510.07867».uniformAttackMeasure_mom_ge_of_cdf_le`,
  `Papers.«arxiv-2510.07867».uniformAttackMeasure_mom_ge_of_clean_cdf_le`: reusable MoM lower-bound
  reductions on `UniformAttackSpace` from conditional outlier-hit or clean-median binomial tails.
- `Papers.«arxiv-2510.07867».mom_lower_bound_of_cdf_le_of_dvd`: exact-divisibility CDF lower bound
  for all $C_1 > 3$ (`k ∣ n`, `α * n ∈ ℕ`, `2 * α * n < k`).
- `Papers.«arxiv-2510.07867».mom_lower_bound_of_cdf_le`: general CDF lower bound (`Lemma B.2`) for
  **all** $C_1 > 3$ without divisibility or integrality assumptions (requiring only `2 * α * n < k`
  and `1 / n ≤ α`).

## Source correspondence

- Lemma B.2 (`\label{lemma:lower_bound}`, `apendice.tex:411-454`) ->
  `mom_lower_bound_of_cdf_le_of_dvd`, `mom_lower_bound_of_cdf_le`

## Formalization notes

- Lemma B.2 (`apendice.tex:411-454`) omits the hypothesis $2 \alpha n < k$ (used implicitly via
  Lemma B.1 at `apendice.tex:390, 428`). Once $2 \alpha n < k$ is restored, the CDF criterion holds
  for every $C_1 > 3$ even without $k \mid n$ or $\alpha n \in \mathbb{N}$ because the block-count
  shift $k \alpha m / C_1$ scales with $k m$ alongside $\mathbb{E}[Z_\alpha]$; see
  `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2510_07867

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory unitInterval

/-! ### Binomial Tail Lower Bounds Near `1 / 2` -/

private lemma binomial_real_Iic_conv_two_ge {k r : ℕ} (hk : 2 ≤ k) (q : unitInterval)
    (hr : ⌈((k - 2 : ℕ) : ℝ) * (q : ℝ)⌉₊ ≤ r) :
    (1 - (q : ℝ)) ^ 2 / 2 ≤ Bin(k, q).real (Set.Iic r) := by
  have hk_eq : k = 2 + (k - 2) := by omega
  have hconv : Bin(k, q) = (Bin(2, q).prod Bin(k - 2, q)).map (fun ab : ℕ × ℕ ↦ ab.1 + ab.2) := by
    conv_lhs => rw [hk_eq]
    rw [← TauCeti.Probability.binomial_conv_binomial 2 (k - 2) q, Measure.conv]
  rw [hconv, map_measureReal_apply Measurable.of_discrete MeasurableSet.of_discrete]
  have hsub : ({0} : Set ℕ) ×ˢ Set.Iic ⌈((k - 2 : ℕ) : ℝ) * (q : ℝ)⌉₊ ⊆
      (fun ab : ℕ × ℕ ↦ ab.1 + ab.2) ⁻¹' Set.Iic r := by
    rintro ⟨a, b⟩ ⟨ha, hb⟩
    simp only [Set.mem_singleton_iff] at ha
    simp only [Set.mem_preimage, Set.mem_Iic, ha, zero_add] at hb ⊢
    exact hb.trans hr
  have hprod_real : (Bin(2, q).prod Bin(k - 2, q)).real
      (({0} : Set ℕ) ×ˢ Set.Iic ⌈((k - 2 : ℕ) : ℝ) * (q : ℝ)⌉₊) =
      Bin(2, q).real {0} * Bin(k - 2, q).real (Set.Iic ⌈((k - 2 : ℕ) : ℝ) * (q : ℝ)⌉₊) := by
    rw [measureReal_def, Measure.prod_prod, ENNReal.toReal_mul, ← measureReal_def,
      ← measureReal_def]
  refine le_trans ?_ (measureReal_mono hsub)
  rw [hprod_real, binomial_real_zero]
  have hmed := one_half_le_binomial_real_Iic_ceil (k - 2) q
  nlinarith [sq_nonneg (1 - (q : ℝ))]

private lemma binomial_real_Iic_floor_ge {k : ℕ} (hk : 2 ≤ k) (q : unitInterval)
    (hq_half : (1 / 2 : ℝ) ≤ (q : ℝ)) :
    (1 - (q : ℝ)) ^ 2 / 2 ≤ Bin(k, q).real (Set.Iic ⌊(k : ℝ) * (q : ℝ)⌋₊) := by
  refine binomial_real_Iic_conv_two_ge hk q ?_
  rw [Nat.ceil_le, Nat.cast_sub hk]; push_cast
  linarith [Nat.lt_floor_add_one ((k : ℝ) * (q : ℝ))]

private lemma binomial_real_Iic_shift_ge (k : ℕ) [NeZero k] {c d : ℝ}
    (hc : 0 ≤ c) (hd0 : 0 ≤ d) (hd : d ≤ 1 / 4) (hpow : c ≤ (1 - 2 * d) ^ k)
    (q : unitInterval) (hq : (q : ℝ) ≤ 1 / 2 + d) :
    c / 8 ≤ Bin(k, q).real (Set.Iic ((k - 1) / 2)) := by
  let q_half : unitInterval := ⟨1 / 2, ⟨by norm_num, by norm_num⟩⟩
  have hhalf : (1 / 8 : ℝ) ≤ Bin(k, q_half).real (Set.Iic ((k - 1) / 2)) := by
    rcases eq_or_ne k 1 with rfl | hk_ne1
    · rw [show Set.Iic ((1 - 1) / 2) = ({0} : Set ℕ) by ext j; simp, binomial_real_zero]
      norm_num [q_half]
    · have hk2 : 2 ≤ k := by have := NeZero.pos k; omega
      have hceil : ⌈((k - 2 : ℕ) : ℝ) * (q_half : ℝ)⌉₊ ≤ (k - 1) / 2 := by
        rw [Nat.ceil_le]; dsimp [q_half]
        have : ((k - 2 : ℕ) : ℝ) ≤ 2 * (((k - 1) / 2 : ℕ) : ℝ) := by
          exact_mod_cast (show k - 2 ≤ 2 * ((k - 1) / 2) by omega)
        linarith
      have h := binomial_real_Iic_conv_two_ge hk2 q_half hceil
      dsimp [q_half] at h; linarith
  have hq0_mem : 1 / 2 + d ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  let q₀ : unitInterval := ⟨1 / 2 + d, hq0_mem⟩
  refine le_trans ?_ (binomial_real_Iic_antitone k ((k - 1) / 2) (q₁ := q) (q₂ := q₀) hq)
  have hsum_eq : ∀ p' : unitInterval, Bin(k, p').real (Set.Iic ((k - 1) / 2)) =
      ∑ j ∈ Finset.Iic ((k - 1) / 2), Bin(k, p').real {j} := fun p' ↦ by
    rw [show Set.Iic ((k - 1) / 2) = ⋃ j ∈ Finset.Iic ((k - 1) / 2), ({j} : Set ℕ) by ext; simp,
      measureReal_biUnion_finset (fun _ _ _ _ hij ↦ Set.disjoint_singleton.mpr hij)
        (fun _ _ ↦ MeasurableSet.of_discrete)]
  rw [hsum_eq q₀]; rw [hsum_eq q_half] at hhalf
  have hterm : ∀ j ∈ Finset.Iic ((k - 1) / 2),
      c * Bin(k, q_half).real {j} ≤ Bin(k, q₀).real {j} := fun j _ ↦ by
    rw [binomial_real_singleton, binomial_real_singleton]
    have hpow1 : (q_half : ℝ) ^ j ≤ (q₀ : ℝ) ^ j :=
      pow_le_pow_left₀ (by norm_num [q_half]) (by dsimp [q_half, q₀]; linarith) j
    have h1q0 : 1 - (q₀ : ℝ) = (1 / 2 : ℝ) * (1 - 2 * d) := by dsimp [q₀]; ring
    have hpow_mono : (1 - 2 * d) ^ k ≤ (1 - 2 * d) ^ (k - j) :=
      pow_le_pow_of_le_one (by linarith) (by linarith) (Nat.sub_le k j)
    have hpow2 : c * (1 - (q_half : ℝ)) ^ (k - j) ≤ (1 - (q₀ : ℝ)) ^ (k - j) := by
      rw [h1q0, mul_pow, show 1 - (q_half : ℝ) = 1 / 2 by norm_num [q_half],
        mul_comm ((1 / 2 : ℝ) ^ (k - j))]
      exact mul_le_mul_of_nonneg_right (hpow.trans hpow_mono) (by positivity)
    have hq0_nn : 0 ≤ (q₀ : ℝ) := hq0_mem.1
    have hch_nn : 0 ≤ c * (1 - (q_half : ℝ)) ^ (k - j) := by
      rw [show 1 - (q_half : ℝ) = 1 / 2 by norm_num [q_half]]; positivity
    calc
      c * ((k.choose j : ℝ) * (q_half : ℝ) ^ j * (1 - (q_half : ℝ)) ^ (k - j))
          = (k.choose j : ℝ) * (q_half : ℝ) ^ j * (c * (1 - (q_half : ℝ)) ^ (k - j)) := by ring
      _ ≤ (k.choose j : ℝ) * (q₀ : ℝ) ^ j * (1 - (q₀ : ℝ)) ^ (k - j) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hpow1 (Nat.cast_nonneg _)) hpow2 hch_nn
          (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hq0_nn j))
  have hsum_le := Finset.sum_le_sum hterm
  rw [← Finset.mul_sum] at hsum_le
  nlinarith

private lemma binomial_real_Iic_near_half_ge (k : ℕ) [NeZero k] (q : unitInterval)
    (hq : (q : ℝ) ≤ 1 / 2 + 1 / (4 * (k : ℝ))) :
    (1 / 16 : ℝ) ≤ Bin(k, q).real (Set.Iic ((k - 1) / 2)) := by
  have hk_pos : 1 ≤ k := NeZero.pos k
  have hkR_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk_pos
  have hkR_one : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_pos
  have hd : 1 / (4 * (k : ℝ)) ≤ 1 / 4 := one_div_le_one_div_of_le (by positivity) (by linarith)
  have h2d : 2 * (1 / (4 * (k : ℝ))) = 1 / (2 * (k : ℝ)) := by field_simp [hkR_pos.ne']; ring
  have hbern : (1 / 2 : ℝ) ≤ (1 - 2 * (1 / (4 * (k : ℝ)))) ^ k := by
    rw [h2d]
    have h1 := one_add_mul_le_pow (a := -(1 / (2 * (k : ℝ)))) (by linarith) k
    rw [show 1 + -(1 / (2 * (k : ℝ))) = 1 - 1 / (2 * (k : ℝ)) by ring] at h1
    have hsimp : 1 + (k : ℝ) * (-(1 / (2 * (k : ℝ)))) = 1 / 2 := by
      field_simp [hkR_pos.ne']; ring
    linarith
  have h := binomial_real_Iic_shift_ge k (c := 1 / 2) (d := 1 / (4 * (k : ℝ)))
    (by norm_num) (by positivity) hd hbern q hq
  linarith

private lemma exp_neg_two_mul_le_one_sub {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.exp (-2 * x) ≤ 1 - x := by
  have hsum := Real.sum_le_exp_of_nonneg (x := 2 * x) (by positivity) 3
  have hquad : 1 + 2 * x + 2 * x ^ 2 ≤ Real.exp (2 * x) := by
    norm_num [Finset.sum_range_succ] at hsum; linarith
  have hprod : 1 ≤ (1 - x) * Real.exp (2 * x) := by
    have hpoly : 1 ≤ (1 - x) * (1 + 2 * x + 2 * x ^ 2) := by nlinarith [sq_nonneg x]
    exact hpoly.trans (mul_le_mul_of_nonneg_left hquad (by linarith))
  rw [show -2 * x = -(2 * x) by ring, Real.exp_neg, inv_eq_one_div, div_le_iff₀ (Real.exp_pos _)]
  exact hprod

private lemma binomial_real_Iic_near_half_eight_thirds (k : ℕ) [NeZero k] (q : unitInterval)
    (hq23 : (q : ℝ) ≤ 2 / 3) (hq : (q : ℝ) ≤ 1 / 2 + 8 / (3 * (k : ℝ))) :
    min ((1 / 3 : ℝ) ^ 11) (Real.exp (-(32 / 3 : ℝ)) / 8) ≤
      Bin(k, q).real (Set.Iic ((k - 1) / 2)) := by
  rcases le_or_gt k 11 with hk11 | hk12
  · refine (min_le_left _ _).trans ?_
    have h0mem : ({0} : Set ℕ) ⊆ Set.Iic ((k - 1) / 2) := by
      intro j hj; simp only [Set.mem_singleton_iff] at hj; simp [hj]
    refine le_trans ?_ (measureReal_mono h0mem)
    rw [binomial_real_zero]
    exact (pow_le_pow_of_le_one (by norm_num) (by norm_num) hk11).trans
      (pow_le_pow_left₀ (by norm_num) (by linarith) k)
  · refine (min_le_right _ _).trans ?_
    have hkR : (12 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk12
    have hkR_pos : (0 : ℝ) < (k : ℝ) := by linarith
    set d : ℝ := 8 / (3 * (k : ℝ))
    have hd0 : 0 ≤ d := by positivity
    have hd : d ≤ 1 / 4 := by
      dsimp [d]; rw [div_le_iff₀ (by positivity)]; linarith
    have hbase : Real.exp (-2 * (2 * d)) ≤ 1 - 2 * d :=
      exp_neg_two_mul_le_one_sub (by positivity) (by linarith)
    have hpow : Real.exp (-(32 / 3 : ℝ)) ≤ (1 - 2 * d) ^ k := by
      have hexp_eq : Real.exp (-(32 / 3 : ℝ)) = (Real.exp (-2 * (2 * d))) ^ k := by
        rw [← Real.exp_nat_mul]; congr 1; dsimp [d]; field_simp [hkR_pos.ne']; ring
      rw [hexp_eq]
      exact pow_le_pow_left₀ (Real.exp_pos _).le hbase k
    exact binomial_real_Iic_shift_ge k (Real.exp_pos _).le hd0 hd hpow q hq

/-! ### Reusable CDF Lower-Bound Reductions on `UniformAttackSpace` -/

/-- Core reusable MoM lower-bound inequality on `UniformAttackSpace`: whenever the conditional
uniform-$s$ probability of `r_shift ≤ lowCleanBlockHitCount` is at least `p_hit`, `2 ≤ k ≤ n`,
`1 / 2 ≤ q ≤ 2 / 3`, `centeredMeanCdf p (n / k) t ≤ q`, and `⌊k * q⌋₊ ≤ (k - 1) / 2 + r_shift`,
the uniform-$s$ attack achieves `t ≤ |medianOfMeans - distMean p|` with probability at least
`p_hit / 18`. -/
lemma uniformAttackMeasure_mom_ge_of_cdf_le {p : Measure ℝ} [IsProbabilityMeasure p]
    {n k s r_shift : ℕ} [NeZero k] (hk2 : 2 ≤ k) (hs : s ≤ n)
    {blocks : Fin k → Finset (Fin n)} (hblocks : IsDisjointBlockFamily blocks)
    {shift t p_hit : ℝ} (hshift : 0 ≤ shift)
    (hU : ((n / k : ℕ) : ℝ) * (distMean p + t) < shift)
    (q : unitInterval) (hq_half : (1 / 2 : ℝ) ≤ (q : ℝ)) (hq_two_thirds : (q : ℝ) ≤ 2 / 3)
    (hcdf : centeredMeanCdf p (n / k) t ≤ (q : ℝ))
    (hfloor : ⌊(k : ℝ) * (q : ℝ)⌋₊ ≤ (k - 1) / 2 + r_shift)
    (hp_hit0 : 0 ≤ p_hit)
    (hhit_cond : ∀ x : Fin n → ℝ,
      p_hit ≤ (uniformOn (Set.univ : Set {S : Finset (Fin n) // S.card = s})).real
        {S | r_shift ≤ lowCleanBlockHitCount blocks x S.1}) :
    p_hit / 18 ≤ (uniformAttackMeasure p n s).real
      {ω | t ≤ |medianOfMeans blocks (attackShiftSample shift ω) - distMean p|} := by
  let countLe : (Fin n → ℝ) → ℕ := fun x ↦
    (Finset.univ.filter fun i : Fin k ↦ blockSampleMean (blocks i) x ≤ distMean p + t).card
  have hm_card : Measurable countLe := measurable_card_cleanBlockMean_le blocks (distMean p + t)
  let A : Set (Fin n → ℝ) := countLe ⁻¹' Set.Iic ⌊(k : ℝ) * (q : ℝ)⌋₊
  have hA_meas : MeasurableSet A :=
    hm_card (MeasurableSet.of_discrete (s := Set.Iic ⌊(k : ℝ) * (q : ℝ)⌋₊))
  let E : Set (UniformAttackSpace n s) :=
    {ω | t ≤ |medianOfMeans blocks (attackShiftSample shift ω) - distMean p|}
  have hE_meas : MeasurableSet E :=
    measurableSet_le measurable_const (continuous_abs.measurable.comp
      ((measurable_medianOfMeans_attackShiftSample blocks shift).sub measurable_const))
  have hA_prob : (1 / 18 : ℝ) ≤ (Measure.pi fun _ : Fin n ↦ p).real A := by
    have hlaw : HasLaw countLe _ (Measure.pi fun _ : Fin n ↦ p) :=
      hasLaw_card_cleanBlockMean_le p hblocks t
    rw [← map_measureReal_apply hm_card MeasurableSet.of_discrete, hlaw.map_eq]
    refine le_trans ?_ (binomial_real_Iic_antitone k ⌊(k : ℝ) * (q : ℝ)⌋₊ (q₂ := q) hcdf)
    refine le_trans ?_ (binomial_real_Iic_floor_ge hk2 q hq_half)
    have h13 : (1 / 3 : ℝ) ≤ 1 - (q : ℝ) := by linarith
    calc
      (1 / 18 : ℝ) = (1 / 3 : ℝ) ^ 2 / 2 := by norm_num
      _ ≤ (1 - (q : ℝ)) ^ 2 / 2 :=
        div_le_div_of_nonneg_right (pow_le_pow_left₀ (by norm_num) h13 2) (by norm_num)
  have hprod := uniformAttackMeasure_real_ge_mul (p := p) hs hA_meas hE_meas
    (fun x ↦ {S | r_shift ≤ lowCleanBlockHitCount blocks x S.1}) hp_hit0
    (fun x hx S hS ↦ by
      have hx' : countLe x ≤ (k - 1) / 2 + r_shift := le_trans hx hfloor
      have hpair : countLe (x, S).1 = countLe x := congrArg countLe rfl
      have hclean_pair : countLe (x, S).1 ≤ (k - 1) / 2 + r_shift :=
        Eq.mp (congrArg (· ≤ (k - 1) / 2 + r_shift) hpair.symm) hx'
      have hS_pair : r_shift ≤ lowCleanBlockHitCount blocks (x, S).1 (x, S).2.1 :=
        Eq.mp (congrArg (r_shift ≤ ·)
          (congrArg₂ (lowCleanBlockHitCount blocks) (rfl : x = (x, S).1) (rfl : S.1 = (x, S).2.1)))
          hS
      have hlt := lt_medianOfMeans_attackShiftSample_of_hit_and_clean_le (ω := (x, S))
        hblocks hshift hU hS_pair hclean_pair
      exact (le_sub_iff_add_le'.mpr hlt.le).trans (le_abs_self _))
    (fun x _ ↦ hhit_cond x)
  calc
    p_hit / 18 = p_hit * (1 / 18 : ℝ) := by ring
    _ ≤ p_hit * (Measure.pi fun _ : Fin n ↦ p).real A := mul_le_mul_of_nonneg_left hA_prob hp_hit0
    _ ≤ (uniformAttackMeasure p n s).real E := hprod

private lemma uniformAttackMeasure_mom_ge_of_clean_prob {p : Measure ℝ} [IsProbabilityMeasure p]
    {n k s : ℕ} [NeZero k] (hs : s ≤ n)
    {blocks : Fin k → Finset (Fin n)} (hblocks : IsDisjointBlockFamily blocks)
    {shift t pA : ℝ} (hshift : 0 ≤ shift)
    (hA_bin : pA ≤ Bin(k, ⟨centeredMeanCdf p (n / k) t,
      ⟨by rw [centeredMeanCdf_def]; exact cdf_nonneg _ t,
       by rw [centeredMeanCdf_def]; exact cdf_le_one _ t⟩⟩).real (Set.Iic ((k - 1) / 2))) :
    pA ≤ (uniformAttackMeasure p n s).real
      {ω | t ≤ |medianOfMeans blocks (attackShiftSample shift ω) - distMean p|} := by
  let countLe : (Fin n → ℝ) → ℕ := fun x ↦
    (Finset.univ.filter fun i : Fin k ↦ blockSampleMean (blocks i) x ≤ distMean p + t).card
  have hm_card : Measurable countLe := measurable_card_cleanBlockMean_le blocks (distMean p + t)
  let A : Set (Fin n → ℝ) := countLe ⁻¹' Set.Iic ((k - 1) / 2)
  have hA_meas : MeasurableSet A :=
    hm_card (MeasurableSet.of_discrete (s := Set.Iic ((k - 1) / 2)))
  let E : Set (UniformAttackSpace n s) :=
    {ω | t ≤ |medianOfMeans blocks (attackShiftSample shift ω) - distMean p|}
  have hE_meas : MeasurableSet E :=
    measurableSet_le measurable_const (continuous_abs.measurable.comp
      ((measurable_medianOfMeans_attackShiftSample blocks shift).sub measurable_const))
  have hA_prob : pA ≤ (Measure.pi fun _ : Fin n ↦ p).real A := by
    have hlaw : HasLaw countLe _ (Measure.pi fun _ : Fin n ↦ p) :=
      hasLaw_card_cleanBlockMean_le p hblocks t
    rwa [← map_measureReal_apply hm_card MeasurableSet.of_discrete, hlaw.map_eq]
  have _ := isProbabilityMeasure_uniformOn_subtype_card hs
  have hprod := uniformAttackMeasure_real_ge_mul (p := p) hs hA_meas hE_meas
    (fun _ ↦ Set.univ) (by norm_num : (0 : ℝ) ≤ 1)
    (fun x hx S _ ↦ by
      have hx' : countLe x ≤ (k - 1) / 2 := hx
      have hclean_gt : distMean p + t < medianOfMeans blocks x := by
        rw [medianOfMeans_def]
        by_contra hle; push Not at hle
        rw [TauCeti.orderStatistic_le_iff, val_momMedianIndex] at hle
        exact not_lt_of_ge hx' hle
      have hmono := medianOfMeans_clean_le_attackShiftSample blocks hshift (x, S)
      exact (show t ≤ medianOfMeans blocks (attackShiftSample shift (x, S)) - distMean p by
        linarith).trans (le_abs_self _))
    (fun _ _ ↦ by rw [probReal_univ])
  linarith

/-- Clean-sample monotonicity lower bound on `UniformAttackSpace`: for any `0 ≤ shift`, if
`centeredMeanCdf p (n / k) t ≤ 1 / 2 + 1 / (4 * k)` then the uniform-$s$ attack achieves
`t ≤ |medianOfMeans - distMean p|` with probability at least `1 / 16`. -/
lemma uniformAttackMeasure_mom_ge_of_clean_cdf_le {p : Measure ℝ} [IsProbabilityMeasure p]
    {n k s : ℕ} [NeZero k] (hs : s ≤ n)
    {blocks : Fin k → Finset (Fin n)} (hblocks : IsDisjointBlockFamily blocks)
    {shift t : ℝ} (hshift : 0 ≤ shift)
    (hcdf : centeredMeanCdf p (n / k) t ≤ 1 / 2 + 1 / (4 * (k : ℝ))) :
    (1 / 16 : ℝ) ≤ (uniformAttackMeasure p n s).real
      {ω | t ≤ |medianOfMeans blocks (attackShiftSample shift ω) - distMean p|} :=
  uniformAttackMeasure_mom_ge_of_clean_prob hs hblocks hshift
    (binomial_real_Iic_near_half_ge k _ hcdf)

private lemma floor_mul_one_half_add_le_of_le (n k : ℕ) {α C₁ y : ℝ}
    (hkαm : (k : ℝ) * (α * ((n / k : ℕ) : ℝ) / C₁) ≤ y) :
    ⌊(k : ℝ) * (1 / 2 + α * ((n / k : ℕ) : ℝ) / C₁)⌋₊ ≤
      (k - 1) / 2 + (⌊y⌋₊ + 1) := by
  have hk_div : (k : ℝ) / 2 ≤ (((k - 1) / 2 : ℕ) : ℝ) + 1 := by
    have : (k : ℝ) ≤ 2 * (((k - 1) / 2 : ℕ) : ℝ) + 2 := by
      exact_mod_cast (show k ≤ 2 * ((k - 1) / 2) + 2 by omega)
    linarith
  have hlt_N : (k : ℝ) * (1 / 2 + α * ((n / k : ℕ) : ℝ) / C₁) <
      (((k - 1) / 2 + (⌊y⌋₊ + 1) + 1 : ℕ) : ℝ) := by
    push_cast; linarith [Nat.lt_floor_add_one y]
  have hfloor_lt : ⌊(k : ℝ) * (1 / 2 + α * ((n / k : ℕ) : ℝ) / C₁)⌋₊ <
      (k - 1) / 2 + (⌊y⌋₊ + 1) + 1 := by
    rcases le_or_gt 0 ((k : ℝ) * (1 / 2 + α * ((n / k : ℕ) : ℝ) / C₁)) with hnn | hneg
    · exact_mod_cast (Nat.floor_le hnn).trans_lt hlt_N
    · rw [Nat.floor_of_nonpos hneg.le]; omega
  omega

lemma floor_mul_one_half_add_le (n k : ℕ) {α C₁ : ℝ}
    (hα : 0 ≤ α) (hC₁ : 0 < C₁) :
    ⌊(k : ℝ) * (1 / 2 + α * ((n / k : ℕ) : ℝ) / C₁)⌋₊ ≤
      (k - 1) / 2 + (⌊α * (n : ℝ) / C₁⌋₊ + 1) := by
  refine floor_mul_one_half_add_le_of_le n k ?_
  have hkm : (k : ℝ) * ((n / k : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.mul_div_le n k
  rw [show (k : ℝ) * (α * ((n / k : ℕ) : ℝ) / C₁) = α * ((k : ℝ) * ((n / k : ℕ) : ℝ)) / C₁ by
    ring]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hkm hα) hC₁.le

private lemma mom_lower_bound_of_hit_cond {C₁ C₂ y : ℝ} (hC₁ : 3 < C₁) (hC₂ : 0 < C₂)
    {n k s : ℕ} [NeZero k] (hn : 1 ≤ n) (hk : k ≤ n) {α : ℝ}
    (hsα : (s : ℝ) ≤ α * (n : ℝ)) (hα_ge : 1 / (n : ℝ) ≤ α) (h2αn : 2 * α * (n : ℝ) < (k : ℝ))
    (hy_nn : 0 ≤ y) (hy_ge : (k : ℝ) * (α * ((n / k : ℕ) : ℝ) / C₁) ≤ y)
    (p : Measure ℝ) [IsProbabilityMeasure p] {blocks : Fin k → Finset (Fin n)}
    (hblocks : IsDisjointBlockFamily blocks) {t : ℝ} (ht : 0 < t)
    (hcdf : centeredMeanCdf p (n / k) t ≤ 1 / 2 + α * ((n / k : ℕ) : ℝ) / C₁)
    (hhit : ∀ x : Fin n → ℝ, C₂ ≤
      (uniformOn (Set.univ : Set {S : Finset (Fin n) // S.card = s})).real
        {S | y < (lowCleanBlockHitCount blocks x S.1 : ℝ)}) :
    ∃ (P : Measure (UniformAttackSpace n s)) (Xstar X : Fin n → UniformAttackSpace n s → ℝ),
      IsProbabilityMeasure P ∧ IsAlphaContaminated p α Xstar X P ∧
      C₂ / 18 ≤ P.real {ω | t ≤ |medianOfMeans blocks (X · ω) - distMean p|} := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hα_pos : 0 < α := lt_of_lt_of_le (by positivity) hα_ge
  have hαn_ge : 1 ≤ α * (n : ℝ) := by
    have := mul_le_mul_of_nonneg_right hα_ge hn_pos.le
    rwa [one_div_mul_cancel hn_pos.ne'] at this
  have hk2 : 2 ≤ k := by
    have : 2 < k := by exact_mod_cast (show (2 : ℝ) < (k : ℝ) by linarith)
    omega
  have hs_le : s ≤ n := by
    have : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hk
    exact_mod_cast (show (s : ℝ) < (n : ℝ) by linarith).le
  let shift : ℝ := (n : ℝ) * (|distMean p| + t + 1)
  have hshift_nn : 0 ≤ shift := by dsimp [shift]; positivity
  have hU : ((n / k : ℕ) : ℝ) * (distMean p + t) < shift := by
    have hm_le : ((n / k : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.div_le_self n k
    calc
      ((n / k : ℕ) : ℝ) * (distMean p + t) ≤ ((n / k : ℕ) : ℝ) * (|distMean p| + t) :=
        mul_le_mul_of_nonneg_left (by linarith [le_abs_self (distMean p)]) (Nat.cast_nonneg _)
      _ ≤ (n : ℝ) * (|distMean p| + t) := mul_le_mul_of_nonneg_right hm_le (by positivity)
      _ < shift := by dsimp [shift]; linarith
  have hq_two_thirds : 1 / 2 + α * ((n / k : ℕ) : ℝ) / C₁ ≤ 2 / 3 := by
    have hkm : (k : ℝ) * ((n / k : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.mul_div_le n k
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast NeZero.pos k
    have hdiv : α * ((n / k : ℕ) : ℝ) / C₁ ≤ (1 / 2 : ℝ) / 3 :=
      div_le_div₀ (by positivity) (by nlinarith) (by positivity) hC₁.le
    linarith
  have hαm_nn : 0 ≤ α * ((n / k : ℕ) : ℝ) / C₁ := by positivity
  let q : unitInterval := ⟨1 / 2 + α * ((n / k : ℕ) : ℝ) / C₁, ⟨by linarith, by linarith⟩⟩
  refine ⟨uniformAttackMeasure p n s, cleanEvalLB, fun j ω ↦ attackShiftSample shift ω j,
    isProbabilityMeasure_uniformAttackMeasure p hs_le,
    isAlphaContaminated_attackShiftSample p hs_le hsα shift, ?_⟩
  refine uniformAttackMeasure_mom_ge_of_cdf_le hk2 hs_le hblocks hshift_nn hU q
    (by dsimp [q]; linarith) hq_two_thirds hcdf
    (floor_mul_one_half_add_le_of_le n k hy_ge) hC₂.le fun x ↦ ?_
  have _ := isProbabilityMeasure_uniformOn_subtype_card hs_le
  refine (hhit x).trans (measureReal_mono fun S hS ↦ ?_)
  change y < (lowCleanBlockHitCount blocks x S.1 : ℝ) at hS
  change ⌊y⌋₊ + 1 ≤ lowCleanBlockHitCount blocks x S.1
  by_contra hnot
  have hlt : lowCleanBlockHitCount blocks x S.1 ≤ ⌊y⌋₊ := by omega
  have hleR : (lowCleanBlockHitCount blocks x S.1 : ℝ) ≤ (⌊y⌋₊ : ℝ) := by exact_mod_cast hlt
  exact not_lt_of_ge (hleR.trans (Nat.floor_le hy_nn)) hS

/-! ### Lemma B.2: Exact-Divisibility and General CDF Lower Bounds -/

/-- Exact-divisibility cumulative-distribution-function MoM lower bound: for every $C_1 > 3$, there
exists $p_0 > 0$ such that for any probability measure `p` with finite mean, any $k \mid n$ and
integer $\alpha n$ with $\alpha \ge 1 / n$ and $2 \alpha n < k \le n$, any disjoint equal-size block
family `blocks`, and any $t > 0$ satisfying
`centeredMeanCdf p (n / k) t ≤ 1 / 2 + α * (n / k) / C₁`, there exists an $\alpha$-contaminated
sample achieving $|\widehat{\mu}_{\mathrm{MoM}} - \mu_{\mathrm{p}}| \ge t$ with probability at
least $p_0$. -/
theorem mom_lower_bound_of_cdf_le_of_dvd {C₁ : ℝ} (hC₁ : 3 < C₁) :
    ∃ p₀ > 0, ∀ {n k s : ℕ} [NeZero k],
      1 ≤ n → k ≤ n → k ∣ n →
      ∀ {α : ℝ}, (s : ℝ) = α * (n : ℝ) → 1 / (n : ℝ) ≤ α → 2 * α * (n : ℝ) < (k : ℝ) →
      ∀ (p : Measure ℝ) [IsProbabilityMeasure p], Integrable (id : ℝ → ℝ) p →
      ∀ {blocks : Fin k → Finset (Fin n)}, IsDisjointBlockFamily blocks →
      ∀ {t : ℝ}, 0 < t → centeredMeanCdf p (n / k) t ≤ 1 / 2 + α * ((n / k : ℕ) : ℝ) / C₁ →
      ∃ (P : Measure (UniformAttackSpace n s))
        (Xstar X : Fin n → UniformAttackSpace n s → ℝ),
        IsProbabilityMeasure P ∧
        IsAlphaContaminated p α Xstar X P ∧
        p₀ ≤ P.real {ω | t ≤ |medianOfMeans blocks (X · ω) - distMean p|} := by
  rcases uniformOn_lowCleanBlockHitCount_gt_of_dvd hC₁ with ⟨C₂, hC₂_pos, hcond⟩
  refine ⟨C₂ / 18, by positivity, ?_⟩
  intro n k s _ hn hk hdvd α hs_eq hα_ge h2αn p _ _ blocks hblocks t ht hcdf
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hα_pos : 0 < α := lt_of_lt_of_le (by positivity) hα_ge
  have hkm : (k : ℝ) * ((n / k : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.mul_div_le n k
  have hy_ge : (k : ℝ) * (α * ((n / k : ℕ) : ℝ) / C₁) ≤ α * (n : ℝ) / C₁ := by
    rw [show (k : ℝ) * (α * ((n / k : ℕ) : ℝ) / C₁) = α * ((k : ℝ) * ((n / k : ℕ) : ℝ)) / C₁ by
      ring]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hkm hα_pos.le) (by linarith)
  exact mom_lower_bound_of_hit_cond hC₁ hC₂_pos hn hk hs_eq.le hα_ge h2αn (by positivity) hy_ge
    p hblocks ht hcdf fun x ↦ (by linarith : C₂ ≤ (9 / 8 : ℝ) * C₂).trans
      (hcond hn hk hdvd hs_eq hα_ge h2αn hblocks x)

/-- General cumulative-distribution-function MoM lower bound (`Lemma B.2`): for every $C_1 > 3$,
there exists $p_0 > 0$ such that for any probability measure `p` with finite mean, any $n \ge 1$,
$1 \le k \le n$, and real $\alpha \ge 1 / n$ with $2 \alpha n < k$, any disjoint equal-size block
family `blocks`, and any $t > 0$ satisfying
`centeredMeanCdf p (n / k) t ≤ 1 / 2 + α * (n / k) / C₁`, there exists an $\alpha$-contaminated
sample achieving $|\widehat{\mu}_{\mathrm{MoM}} - \mu_{\mathrm{p}}| \ge t$ with probability at
least $p_0$. -/
theorem mom_lower_bound_of_cdf_le {C₁ : ℝ} (hC₁ : 3 < C₁) :
    ∃ p₀ > 0, ∀ {n k : ℕ} [NeZero k],
      1 ≤ n → k ≤ n →
      ∀ {α : ℝ}, 1 / (n : ℝ) ≤ α → 2 * α * (n : ℝ) < (k : ℝ) →
      ∀ (p : Measure ℝ) [IsProbabilityMeasure p], Integrable (id : ℝ → ℝ) p →
      ∀ {blocks : Fin k → Finset (Fin n)}, IsDisjointBlockFamily blocks →
      ∀ {t : ℝ}, 0 < t → centeredMeanCdf p (n / k) t ≤ 1 / 2 + α * ((n / k : ℕ) : ℝ) / C₁ →
      ∃ (P : Measure (UniformAttackSpace n ⌊α * (n : ℝ)⌋₊))
        (Xstar X : Fin n → UniformAttackSpace n ⌊α * (n : ℝ)⌋₊ → ℝ),
        IsProbabilityMeasure P ∧
        IsAlphaContaminated p α Xstar X P ∧
        p₀ ≤ P.real {ω | t ≤ |medianOfMeans blocks (X · ω) - distMean p|} := by
  let δ : ℝ := 35 / 104 - 1 / C₁
  have hδ_pos : 0 < δ := by
    dsimp [δ]
    have h13 : 1 / C₁ < 1 / 3 := one_div_lt_one_div_of_lt (by positivity) hC₁
    linarith
  let p_small : ℝ := min ((1 / 3 : ℝ) ^ 11) (Real.exp (-(32 / 3 : ℝ)) / 8)
  have hp_small_pos : 0 < p_small := lt_min (by positivity) (by positivity)
  let p_large : ℝ := δ ^ 2 / 9
  have hp_large_pos : 0 < p_large := by positivity
  refine ⟨min p_large p_small, lt_min hp_large_pos hp_small_pos, ?_⟩
  intro n k _ hn hk α hα_ge h2αn p _ _ blocks hblocks t ht hcdf
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast NeZero.pos k
  have hα_pos : 0 < α := lt_of_lt_of_le (by positivity) hα_ge
  set s : ℕ := ⌊α * (n : ℝ)⌋₊
  set m : ℕ := n / k
  have hs_le_αn : (s : ℝ) ≤ α * (n : ℝ) := Nat.floor_le (by positivity)
  have hs_le : s ≤ n := by
    have : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hk
    exact_mod_cast (show (s : ℝ) < (n : ℝ) by linarith).le
  have hm_pos : 1 ≤ m := Nat.div_pos hk (NeZero.pos k)
  have hkm_le : (k : ℝ) * (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.mul_div_le n k
  have hαm_lt_half : α * (m : ℝ) < 1 / 2 := by
    have : 2 * (α * (m : ℝ)) * (k : ℝ) < (k : ℝ) := by
      calc 2 * (α * (m : ℝ)) * (k : ℝ) = 2 * α * ((k : ℝ) * (m : ℝ)) := by ring
        _ ≤ 2 * α * (n : ℝ) := mul_le_mul_of_nonneg_left hkm_le (by positivity)
        _ < (k : ℝ) := h2αn
    nlinarith
  rcases lt_or_ge (α * (n : ℝ)) 8 with hαn_lt8 | hαn_ge8
  · refine ⟨uniformAttackMeasure p n s, cleanEvalLB, fun j ω ↦ attackShiftSample 0 ω j,
      isProbabilityMeasure_uniformAttackMeasure p hs_le,
      isAlphaContaminated_attackShiftSample p hs_le hs_le_αn 0, ?_⟩
    refine (min_le_right p_large p_small).trans ?_
    refine uniformAttackMeasure_mom_ge_of_clean_prob hs_le hblocks le_rfl ?_
    have hq23 : centeredMeanCdf p m t ≤ 2 / 3 := by
      have hdiv : α * (m : ℝ) / C₁ ≤ (1 / 2 : ℝ) / 3 :=
        div_le_div₀ (by positivity) hαm_lt_half.le (by positivity) hC₁.le
      linarith
    have hq83 : centeredMeanCdf p m t ≤ 1 / 2 + 8 / (3 * (k : ℝ)) := by
      have hdiv : α * (m : ℝ) / C₁ ≤ 8 / (3 * (k : ℝ)) := by
        rw [div_le_div_iff₀ (by linarith) (by positivity)]
        have hkmα : (k : ℝ) * (α * (m : ℝ)) ≤ α * (n : ℝ) := by
          rw [show (k : ℝ) * (α * (m : ℝ)) = α * ((k : ℝ) * (m : ℝ)) by ring]
          exact mul_le_mul_of_nonneg_left hkm_le hα_pos.le
        nlinarith
      linarith
    exact binomial_real_Iic_near_half_eight_thirds k _ hq23 hq83
  · set z : ℝ := (k : ℝ) * (α * (m : ℝ))
    have hkm_gt : (n : ℝ) / 2 < (k : ℝ) * (m : ℝ) := by
      have hdiv_lt : n < m * k + k := Nat.lt_div_mul_add (NeZero.pos k)
      have h2m : m * k + k ≤ 2 * (k * m) := by nlinarith
      have hR : (n : ℝ) < 2 * ((k : ℝ) * (m : ℝ)) := by exact_mod_cast hdiv_lt.trans_le h2m
      linarith
    have hz_ge4 : 4 ≤ z := by
      have : α * ((n : ℝ) / 2) < z := by
        rw [show z = α * ((k : ℝ) * (m : ℝ)) by dsimp [z]; ring]
        exact mul_lt_mul_of_pos_left hkm_gt hα_pos
      linarith
    have hs_ge78 : (7 / 8 : ℝ) * (α * (n : ℝ)) ≤ (s : ℝ) := by
      linarith [Nat.lt_floor_add_one (α * (n : ℝ))]
    set u : ℝ := (s : ℝ) * (m : ℝ) / (n : ℝ)
    have hu_nn : 0 ≤ u := by positivity
    have hu_le : u ≤ 1 / 2 := by
      dsimp [u]; rw [div_le_iff₀ hn_pos]
      have h1 : 2 * ((s : ℝ) * (m : ℝ)) ≤ 2 * (α * (n : ℝ)) * (m : ℝ) := by
        nlinarith [Nat.cast_nonneg (α := ℝ) m]
      have h2 : 2 * (α * (n : ℝ)) * (m : ℝ) ≤ (k : ℝ) * (m : ℝ) := by
        nlinarith [Nat.cast_nonneg (α := ℝ) m]
      linarith
    have hexp_lb : 2 * (5 / 13 : ℝ) * u ≤ 1 - Real.exp (-u) :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left one_sub_exp_neg_one_half_ge
        (by positivity)) hu_nn).trans (one_sub_exp_neg_ge_linear hu_nn hu_le)
    have hM_ge : (k : ℝ) / 2 ≤ (((k + 1) / 2 : ℕ) : ℝ) := by
      have : (k : ℝ) ≤ 2 * (((k + 1) / 2 : ℕ) : ℝ) := by
        exact_mod_cast (show k ≤ 2 * ((k + 1) / 2) by omega)
      linarith
    set μ_lb : ℝ := (35 / 104 : ℝ) * z
    set y : ℝ := z / C₁
    have hμ_lb : μ_lb ≤ (((k + 1) / 2 : ℕ) : ℝ) *
        (1 - Real.exp (-(s : ℝ) * (m : ℝ) / (n : ℝ))) := by
      rw [show -(s : ℝ) * (m : ℝ) / (n : ℝ) = -u by dsimp [u]; ring]
      have hku : (7 / 8 : ℝ) * z ≤ (k : ℝ) * u := by
        dsimp [u, z]
        rw [show (k : ℝ) * ((s : ℝ) * (m : ℝ) / (n : ℝ)) =
          ((s : ℝ) / (n : ℝ)) * ((k : ℝ) * (m : ℝ)) by ring,
          show (7 / 8 : ℝ) * ((k : ℝ) * (α * (m : ℝ))) =
          ((7 / 8 : ℝ) * α) * ((k : ℝ) * (m : ℝ)) by ring]
        have hs_div : (7 / 8 : ℝ) * α ≤ (s : ℝ) / (n : ℝ) := by
          rw [le_div_iff₀ hn_pos]; linarith
        exact mul_le_mul_of_nonneg_right hs_div (by positivity)
      have hprod : μ_lb ≤ ((k : ℝ) / 2) * (2 * (5 / 13 : ℝ) * u) := by
        calc
          μ_lb = (5 / 13 : ℝ) * ((7 / 8 : ℝ) * z) := by dsimp [μ_lb]; ring
          _ ≤ (5 / 13 : ℝ) * ((k : ℝ) * u) := mul_le_mul_of_nonneg_left hku (by positivity)
          _ = ((k : ℝ) / 2) * (2 * (5 / 13 : ℝ) * u) := by ring
      exact hprod.trans (mul_le_mul hM_ge hexp_lb (by positivity)
        (by linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr hu_nn)]))
    have hy_lt : y < μ_lb := by
      dsimp [y, μ_lb]; rw [div_eq_mul_one_div, mul_comm (35 / 104 : ℝ)]
      exact mul_lt_mul_of_pos_left (by dsimp [δ] at hδ_pos; linarith) (by linarith)
    have hhit : ∀ x : Fin n → ℝ, 2 * δ ^ 2 ≤
        (uniformOn (Set.univ : Set {S : Finset (Fin n) // S.card = s})).real
          {S | y < (lowCleanBlockHitCount blocks x S.1 : ℝ)} := fun x ↦ by
      refine le_trans ?_ (uniformOn_lowCleanBlockHitCount_gt_ge hn hs_le hblocks x
        (by positivity) hy_lt hμ_lb)
      rw [show μ_lb - y = δ * z by dsimp [μ_lb, y, δ]; ring, le_div_iff₀ (by positivity)]
      have hquad : 2 * (μ_lb + μ_lb ^ 2) ≤ z ^ 2 := by
        dsimp [μ_lb]; nlinarith [hz_ge4]
      nlinarith [sq_nonneg δ]
    have hy_eq : (k : ℝ) * (α * ((n / k : ℕ) : ℝ) / C₁) = y := by dsimp [y, z, m]; ring
    rcases mom_lower_bound_of_hit_cond hC₁ (by positivity : 0 < 2 * δ ^ 2) hn hk hs_le_αn hα_ge
        h2αn (by positivity) hy_eq.le p hblocks ht hcdf hhit with
      ⟨P, Xstar, X, hP, hcont, hprob⟩
    refine ⟨P, Xstar, X, hP, hcont, (min_le_left p_large p_small).trans ?_⟩
    dsimp [p_large]; linarith

end Papers.arxiv_2510_07867
