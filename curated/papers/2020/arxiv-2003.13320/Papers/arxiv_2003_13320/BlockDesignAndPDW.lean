module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kai Niu, Yan Li, "Polar Coded Diversity on
   Block Fading Channels via Polar Spectrum", arXiv:2003.13320 (v1),
   https://arxiv.org/abs/2003.13320, DOI: https://doi.org/10.1109/TSP.2021.3094652. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2003_13320.ScDecodingBounds
public import Papers.arxiv_2003_13320.SplitMacWilliamsAndEnum

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic.FinCases
import TauCeti.Analysis.SpecialFunctions.Log.SumExp

/-!
# Block-Fading Design Criteria, Theorem 2 Analysis, and Polarized Diversity Weight

This module formalizes Section III.C (design criteria on block Rayleigh fading channels) and
Section IV.A (construction metrics in block mapping, Theorem 2, Metric 1, and Example 1)
of Kai Niu and Yan Li, "Polar Coded Diversity on Block Fading Channels via Polar Spectrum"
(`arXiv:2003.13320v1`), under standard Lean axioms.

## Main declarations

* **Product distance & design criteria**: `productDistance`, `realProductDistance`,
  `prod_inv_one_add_le_prod_inv`, `prod_inv_one_add_lt_prod_inv`,
  `avgPEP_le_productDistance_mul_snr_neg_pow`, `realProductDistance_le_div_pow`,
  `realProductDistance_eq_div_pow_iff`, `uniformBlockWeight_isMax_productDistance`,
  `uniform_min_productDistance_upper_bound`, `avgPEP_zero_le_uniform_snr_neg_pow`.
* **Full diversity criterion**: `HasFullBlockDiversity`,
  `hasFullBlockDiversity_iff_splitPolarSpectrum`, `polarizedChannelErrorProb_le_diversity_order`,
  `scBlockErrorProb_le_diversity_order`, `hasFullBlockDiversity_two_of_two_pow_le`,
  `hasFullBlockDiversity_sixteen_eight`, `not_hasFullBlockDiversity_sixteen_zero`.
* **Theorem 2 & low-SNR analysis**: `blockSpecLogScaled`, `integral_exp_blockSpecLogScaled_mul`,
  `prod_integral_exp_blockSpecLogScaled_mul`, `polarizedChannelErrorProb_le_integral_eq20`,
  `integral_blockTail_eq_add`, `integral_blockTail_I1`, `integral_blockTail_I2`,
  `integral_blockTail_I2_le_eq22`, `integral_blockTail_I2_le`, `tendsto_blockTail_I1`,
  `theorem3ApproxBound`, `theorem3_counterexample`.
* **PDW metric & Example 1**: `minWeightBlockPatterns`, `blockLogUpperMetric`, `blockPdwScore`,
  `sup'_le_log_sum_exp_le`, `log_minWeight_theorem3Approx_sandwich`,
  `two_mul_blockPdwScore_le_blockLogUpperMetric`, `blockPdwScore_one`, `twoBlockMinWeightPairs`,
  `blockPdwScore_two`, `blockPdwScore_two_upper`, `polarSubcodeMinWeight_four_eight`, and
  `two_mul_blockPdwScore_le_blockLogUpperMetric_sixteen_eight`.

## Source correspondence

* `TSP_Block_Fading_Polar_Spectrum.tex` (`arXiv:2003.13320v1`):
  * Section III.C (Eqs. (16)–(18), Lemma 1, design criteria): `productDistance`,
    `realProductDistance`, `avgPEP_le_productDistance_mul_snr_neg_pow`,
    `realProductDistance_eq_div_pow_iff`, `uniform_min_productDistance_upper_bound`,
    `HasFullBlockDiversity`, `polarizedChannelErrorProb_le_diversity_order`,
    `scBlockErrorProb_le_diversity_order`.
  * Section IV.A (Theorem 2, Eqs. (19)–(22), Metric 1, Eq. (24), Example 1):
    `blockSpecLogScaled`, `integral_exp_blockSpecLogScaled_mul`, `integral_blockTail_eq_add`,
    `integral_blockTail_I1`, `integral_blockTail_I2`, `integral_blockTail_I2_le`,
    `tendsto_blockTail_I1`, `theorem3ApproxBound`, `theorem3_counterexample`,
    `blockLogUpperMetric`, `blockPdwScore`, `blockPdwScore_one`, `blockPdwScore_two`,
    `blockPdwScore_two_upper`.

## Formalization notes

* In Theorem 2 (lines 300–333), line 323 drops $I_1$ on $(0, \gamma]$ by
  claiming $I_1 \approx 0$ as $\gamma \approx 0$. However, `tendsto_blockTail_I1` proves
  $I_1(\gamma) \to e^V (1 - e^{-1}) > 0$ as $\gamma \to 0^+$. Consequently, `theorem3ApproxBound`
  is an informal approximation rather than an upper bound: `theorem3_counterexample` exhibits
  `theorem3ApproxBound < polarizedChannelErrorProb` at $N = 2$, $L = 2$, $M = 1$, $i = 2$,
  $E_s = 1$, $N_0 = 100$.
-/

public section

namespace Papers.arxiv_2003_13320

open Finset Matrix MeasureTheory ProbabilityTheory Set
open scoped Topology

/-! ### 1. Product Distance and High-SNR Design Criteria (Section III.C) -/

/-- Product distance $\prod_{l=1}^L d_l$ of a block Hamming weight vector `d : Fin L → ℕ`. -/
def productDistance {L : ℕ} (d : Fin L → ℕ) : ℕ := ∏ l : Fin L, d l

/-- Definitional formula for `productDistance`. -/
theorem productDistance_def {L : ℕ} :
    (productDistance : (Fin L → ℕ) → ℕ) = fun d ↦ ∏ l : Fin L, d l := by rfl

@[simp, grind =]
theorem productDistance_apply {L : ℕ} (d : Fin L → ℕ) :
    productDistance d = ∏ l : Fin L, d l := by rfl

/-- Real-valued product distance $\prod_{l=1}^L d_l$ for relaxed optimization over `Fin L → ℝ`. -/
def realProductDistance {L : ℕ} (d : Fin L → ℝ) : ℝ := ∏ l : Fin L, d l

/-- Definitional formula for `realProductDistance`. -/
theorem realProductDistance_def {L : ℕ} :
    (realProductDistance : (Fin L → ℝ) → ℝ) = fun d ↦ ∏ l : Fin L, d l := by rfl

@[simp, grind =]
theorem realProductDistance_apply {L : ℕ} (d : Fin L → ℝ) :
    realProductDistance d = ∏ l : Fin L, d l := by rfl

/-- `productDistance d` is positive if and only if every block weight `d l` is positive. -/
theorem productDistance_pos_iff {L : ℕ} {d : Fin L → ℕ} :
    0 < productDistance d ↔ ∀ l : Fin L, 0 < d l := by
  rw [productDistance_apply]
  refine ⟨fun h l ↦ Nat.pos_of_ne_zero fun hl ↦ ?_, fun h ↦ Finset.prod_pos fun l _ ↦ h l⟩
  rw [Finset.prod_eq_zero (Finset.mem_univ l) hl] at h
  exact lt_irrefl 0 h

private lemma realProductDistance_cast {L : ℕ} (d : Fin L → ℕ) :
    (productDistance d : ℝ) = realProductDistance (fun l ↦ (d l : ℝ)) := by
  simp [productDistance_apply, realProductDistance_apply]

/-- High-SNR product bound (Eq. (16)): for positive `d l` and `0 < snr`,
$\prod_{l=1}^L (1 + d_l \cdot \mathrm{snr})^{-1} \le
(\prod_{l=1}^L d_l)^{-1} \mathrm{snr}^{-L}$. -/
theorem prod_inv_one_add_le_prod_inv {L : ℕ} {d : Fin L → ℝ} {snr : ℝ}
    (hd : ∀ l : Fin L, 0 < d l) (hsnr : 0 < snr) :
    ∏ l : Fin L, (1 / (1 + d l * snr)) ≤ (realProductDistance d)⁻¹ * snr ^ (-(L : ℤ)) := by
  have hle : ∀ l ∈ (Finset.univ : Finset (Fin L)),
      (1 : ℝ) / (1 + d l * snr) ≤ (d l)⁻¹ * snr⁻¹ := fun l _ ↦ by
    have hlt := one_div_lt_one_div_of_lt (mul_pos (hd l) hsnr)
      (by linarith : d l * snr < 1 + d l * snr)
    rw [one_div (d l * snr), mul_inv] at hlt
    exact hlt.le
  calc ∏ l : Fin L, (1 / (1 + d l * snr))
      ≤ ∏ l : Fin L, ((d l)⁻¹ * snr⁻¹) :=
        Finset.prod_le_prod₀ (fun l _ ↦ by positivity [hd l]) hle
    _ = (∏ l : Fin L, (d l)⁻¹) * (∏ _ : Fin L, snr⁻¹) := Finset.prod_mul_distrib
    _ = (realProductDistance d)⁻¹ * snr ^ (-(L : ℤ)) := by
        rw [Finset.prod_inv_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          ← realProductDistance_apply, _root_.zpow_neg, zpow_natCast, inv_pow]

/-- Strict high-SNR product bound (Eq. (16)) when `0 < L`. -/
theorem prod_inv_one_add_lt_prod_inv {L : ℕ} (hL : 0 < L) {d : Fin L → ℝ} {snr : ℝ}
    (hd : ∀ l : Fin L, 0 < d l) (hsnr : 0 < snr) :
    ∏ l : Fin L, (1 / (1 + d l * snr)) < (realProductDistance d)⁻¹ * snr ^ (-(L : ℤ)) := by
  have hne : (Finset.univ : Finset (Fin L)).Nonempty := ⟨⟨0, hL⟩, Finset.mem_univ _⟩
  have hlt : ∀ l ∈ (Finset.univ : Finset (Fin L)),
      (1 : ℝ) / (1 + d l * snr) < (d l)⁻¹ * snr⁻¹ := fun l _ ↦ by
    have hlt := one_div_lt_one_div_of_lt (mul_pos (hd l) hsnr)
      (by linarith : d l * snr < 1 + d l * snr)
    rw [one_div (d l * snr), mul_inv] at hlt
    exact hlt
  calc ∏ l : Fin L, (1 / (1 + d l * snr))
      < ∏ l : Fin L, ((d l)⁻¹ * snr⁻¹) :=
        Finset.prod_lt_prod_of_nonempty₀ (fun l _ ↦ by positivity [hd l]) hlt hne
    _ = (realProductDistance d)⁻¹ * snr ^ (-(L : ℤ)) := by
        rw [Finset.prod_mul_distrib, Finset.prod_inv_distrib, Finset.prod_const,
          Finset.card_univ, Fintype.card_fin, ← realProductDistance_apply,
          _root_.zpow_neg, zpow_natCast, inv_pow]

/-- **Eq. (16)**: high-SNR PEP upper bound in terms of `productDistance`
when every block Hamming distance `blockHammingDistVec hN c0 c1 l` is positive. -/
theorem avgPEP_le_productDistance_mul_snr_neg_pow {L M N : ℕ} (hN : L * M = N)
    {Es N0 : ℝ} (hEs : 0 < Es) (hN0 : 0 < N0) {c0 c1 : Fin N → ZMod 2}
    (hd : ∀ l : Fin L, 0 < blockHammingDistVec hN c0 c1 l) :
    avgPEP hN Es N0 c0 c1 ≤
      (productDistance (blockHammingDistVec hN c0 c1) : ℝ)⁻¹ * (Es / N0) ^ (-(L : ℤ)) := by
  refine (avgPEP_le_prod_inv hN hEs.le hN0 c0 c1).trans ?_
  rw [realProductDistance_cast]
  exact prod_inv_one_add_le_prod_inv (fun l ↦ Nat.cast_pos.mpr (hd l)) (div_pos hEs hN0)

/-- All-zero codeword specialization of `avgPEP_le_productDistance_mul_snr_neg_pow` (Eq. (16)). -/
theorem avgPEP_zero_le_productDistance_mul_snr_neg_pow {L M N : ℕ} (hN : L * M = N)
    {Es N0 : ℝ} (hEs : 0 < Es) (hN0 : 0 < N0) {c : Fin N → ZMod 2}
    (hd : ∀ l : Fin L, 0 < blockWeightVec hN c l) :
    avgPEP hN Es N0 0 c ≤
      (productDistance (blockWeightVec hN c) : ℝ)⁻¹ * (Es / N0) ^ (-(L : ℤ)) := by
  have hd' : ∀ l : Fin L, 0 < blockHammingDistVec hN 0 c l := by
    rw [blockHammingDistVec_zero_left]; exact hd
  have h := avgPEP_le_productDistance_mul_snr_neg_pow hN hEs hN0 hd'
  rwa [blockHammingDistVec_zero_left] at h

/-- **Eq. (17) / Lemma 1 upper bound**: for `0 < L`, nonnegative `d : Fin L → ℝ` summing to `D`,
$\prod_{l=1}^L d_l \le (D / L)^L$. -/
theorem realProductDistance_le_div_pow {L : ℕ} (hL : 0 < L) {d : Fin L → ℝ} {D : ℝ}
    (hd : ∀ l : Fin L, 0 ≤ d l) (hsum : ∑ l : Fin L, d l = D) :
    realProductDistance d ≤ (D / (L : ℝ)) ^ L := by
  have hL0 : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hL.ne'
  have hw' : ∑ _ : Fin L, (1 : ℝ) / (L : ℝ) = 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one_div_cancel hL0]
  have ham := Real.geom_mean_le_arith_mean_weighted Finset.univ
    (fun _ ↦ (1 : ℝ) / (L : ℝ)) d (fun _ _ ↦ by positivity) hw' (fun l _ ↦ hd l)
  rw [Real.finsetProd_rpow _ _ (fun l _ ↦ hd l), ← Finset.mul_sum, hsum] at ham
  have hprod_nn : 0 ≤ ∏ l : Fin L, d l := Finset.prod_nonneg fun l _ ↦ hd l
  have hpow := pow_le_pow_left₀ (Real.rpow_nonneg hprod_nn _) ham L
  rw [← Real.rpow_natCast, ← Real.rpow_mul hprod_nn, one_div_mul_cancel hL0,
    Real.rpow_one] at hpow
  simpa [realProductDistance_apply, div_eq_mul_inv, mul_comm] using hpow

/-- **Lemma 1** (Eq. (17)): equality in
`realProductDistance_le_div_pow` holds if and only if $d_l = D / L$ for all $l$. -/
theorem realProductDistance_eq_div_pow_iff {L : ℕ} (hL : 0 < L) {d : Fin L → ℝ} {D : ℝ}
    (hd : ∀ l : Fin L, 0 ≤ d l) (hsum : ∑ l : Fin L, d l = D) :
    realProductDistance d = (D / (L : ℝ)) ^ L ↔ ∀ l : Fin L, d l = D / (L : ℝ) := by
  have hL0 : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hL.ne'
  have hD_nn : 0 ≤ D := hsum ▸ Finset.sum_nonneg fun l _ ↦ hd l
  have hw' : ∑ _ : Fin L, (1 : ℝ) / (L : ℝ) = 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one_div_cancel hL0]
  have heq := Real.geom_mean_eq_arith_mean_weighted_iff_of_pos' Finset.univ
    (fun _ ↦ (1 : ℝ) / (L : ℝ)) d (fun _ _ ↦ by positivity) hw' (fun l _ ↦ hd l)
  rw [Real.finsetProd_rpow _ _ (fun l _ ↦ hd l), ← Finset.mul_sum, hsum,
    one_div_mul_eq_div] at heq
  simp only [Finset.mem_univ, forall_true_left] at heq
  rw [realProductDistance_apply]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hrpow : (∏ l : Fin L, d l) ^ ((1 : ℝ) / (L : ℝ)) =
        ((D / (L : ℝ)) ^ (L : ℕ)) ^ ((1 : ℝ) / (L : ℝ)) := by rw [h]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
      mul_one_div_cancel hL0, Real.rpow_one] at hrpow
    exact heq.mp hrpow
  · simp_rw [h]; rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- The uniform vector `fun _ ↦ D / L` is positive, sums to `D`, attains `(D / L) ^ L`, and
maximizes `realProductDistance` over all positive vectors summing to `D` (Eq. (17)). -/
theorem uniformBlockWeight_isMax_productDistance {L : ℕ} (hL : 0 < L) {D : ℝ} (hD : 0 < D) :
    let u : Fin L → ℝ := fun _ ↦ D / (L : ℝ)
    (∀ l : Fin L, 0 < u l) ∧ (∑ l : Fin L, u l = D) ∧
      realProductDistance u = (D / (L : ℝ)) ^ L ∧
      (∀ d : Fin L → ℝ, (∀ l, 0 < d l) → ∑ l, d l = D →
        realProductDistance d ≤ realProductDistance u) := by
  intro u
  have hL0 : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hL.ne'
  have hu : realProductDistance u = (D / (L : ℝ)) ^ L := by
    simp [u, realProductDistance_apply, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← div_pow]
  refine ⟨fun _ ↦ div_pos hD (Nat.cast_pos.mpr hL), ?_, hu, ?_⟩
  · simp [u, Finset.sum_const, Finset.card_univ, Fintype.card_fin, mul_div_cancel₀ D hL0]
  · intro d hd hsum; rw [hu]
    exact realProductDistance_le_div_pow hL (fun l ↦ (hd l).le) hsum

/-- Integer codeword specialization of Lemma 1: $\prod_{l=1}^L d_l \le (d / L)^L$. -/
theorem prod_blockWeightVec_le {L M N : ℕ} (hN : L * M = N) (hL : 0 < L)
    (c : Fin N → ZMod 2) :
    ∏ l : Fin L, (blockWeightVec hN c l : ℝ) ≤ ((hammingNorm c : ℝ) / (L : ℝ)) ^ L := by
  rw [← realProductDistance_apply]
  refine realProductDistance_le_div_pow hL (fun l ↦ Nat.cast_nonneg _) ?_
  exact_mod_cast sum_blockWeightVec hN c

/-- **Eq. (18)**: lower bound comparing the uniform high-SNR bound
`((D / L) * snr) ^ (-L)` against `(realProductDistance d)⁻¹ * snr ^ (-L)`. -/
theorem uniform_min_productDistance_upper_bound {L : ℕ} (hL : 0 < L) {d : Fin L → ℝ}
    {D snr : ℝ} (hd : ∀ l : Fin L, 0 < d l) (hsum : ∑ l : Fin L, d l = D) (hsnr : 0 < snr) :
    ((D / (L : ℝ)) * snr) ^ (-(L : ℤ)) ≤ (realProductDistance d)⁻¹ * snr ^ (-(L : ℤ)) := by
  have hprod_pos : 0 < realProductDistance d := by
    rw [realProductDistance_apply]; exact Finset.prod_pos fun l _ ↦ hd l
  have hle := realProductDistance_le_div_pow hL (fun l ↦ (hd l).le) hsum
  have hinv := (inv_le_inv₀ (hle.trans_lt' hprod_pos) hprod_pos).mpr hle
  rw [mul_zpow]
  refine mul_le_mul_of_nonneg_right ?_ (zpow_nonneg hsnr.le _)
  rwa [_root_.zpow_neg, zpow_natCast]

/-- Equality condition in `uniform_min_productDistance_upper_bound`: equality holds iff
`∀ l, d l = D / L`. -/
theorem uniform_min_productDistance_upper_bound_eq_iff {L : ℕ} (hL : 0 < L) {d : Fin L → ℝ}
    {D snr : ℝ} (hd : ∀ l : Fin L, 0 < d l) (hsum : ∑ l : Fin L, d l = D) (hsnr : 0 < snr) :
    ((D / (L : ℝ)) * snr) ^ (-(L : ℤ)) = (realProductDistance d)⁻¹ * snr ^ (-(L : ℤ)) ↔
      ∀ l : Fin L, d l = D / (L : ℝ) := by
  rw [mul_zpow, mul_right_cancel_iff_of_pos (zpow_pos hsnr _), _root_.zpow_neg, zpow_natCast,
    _root_.inv_inj, eq_comm]
  exact realProductDistance_eq_div_pow_iff hL (fun l ↦ (hd l).le) hsum

/-- **Eq. (18)** on codewords: if all `L` block weights of `c` equal `(hammingNorm c) / L`, then
$P(\mathbf{0} \to \mathbf{c}) \le ((d / L) (E_s / N_0))^{-L}$. -/
theorem avgPEP_zero_le_uniform_snr_neg_pow {L M N : ℕ} (hN : L * M = N) (hL : 0 < L)
    {Es N0 : ℝ} (hEs : 0 < Es) (hN0 : 0 < N0) {c : Fin N → ZMod 2} (hc : 0 < hammingNorm c)
    (hunif : ∀ l : Fin L, (L : ℝ) * (blockWeightVec hN c l : ℝ) = hammingNorm c) :
    avgPEP hN Es N0 0 c ≤ (((hammingNorm c : ℝ) / (L : ℝ)) * (Es / N0)) ^ (-(L : ℤ)) := by
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  have hd_eq : ∀ l : Fin L, (blockWeightVec hN c l : ℝ) = (hammingNorm c : ℝ) / (L : ℝ) :=
    fun l ↦ eq_div_of_mul_eq hLpos.ne' (by simpa [mul_comm] using hunif l)
  have hd_pos : ∀ l : Fin L, 0 < blockWeightVec hN c l := fun l ↦ by
    rw [← Nat.cast_pos (α := ℝ), hd_eq l]; exact div_pos (Nat.cast_pos.mpr hc) hLpos
  refine (avgPEP_zero_le_productDistance_mul_snr_neg_pow hN hEs hN0 hd_pos).trans_eq ?_
  rw [realProductDistance_cast, realProductDistance_apply]
  simp_rw [hd_eq, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← zpow_natCast, ← _root_.zpow_neg, ← mul_zpow]

/-! ### 2. Full Diversity Criterion and Non-Vacuity Witnesses (Section III.C) -/

/-- **Full diversity criterion** (Section III.C, line 289): every codeword `c ∈ D_N^{(i)}` has
strictly positive Hamming weight on every one of the `L` fading blocks. -/
def HasFullBlockDiversity {n L M : ℕ} (hN : L * M = 2 ^ n) (j : Fin (2 ^ n)) : Prop :=
  ∀ c ∈ polarCosetSubcode n j, ∀ l : Fin L, 0 < blockWeightVec hN c l

/-- Definitional formula for `HasFullBlockDiversity`. -/
theorem hasFullBlockDiversity_def {n L M : ℕ} (hN : L * M = 2 ^ n) (j : Fin (2 ^ n)) :
    HasFullBlockDiversity hN j =
      ∀ c ∈ polarCosetSubcode n j, ∀ l : Fin L, 0 < blockWeightVec hN c l := by rfl

/-- `HasFullBlockDiversity hN j` holds iff every weight partition `d` with nonzero split polar
spectrum $A_N^{(i)}(\mathbf{d}) \ne 0$ has positive product distance. -/
theorem hasFullBlockDiversity_iff_splitPolarSpectrum {n L M : ℕ} (hN : L * M = 2 ^ n)
    (j : Fin (2 ^ n)) :
    HasFullBlockDiversity hN j ↔
      ∀ d : Fin L → ℕ, splitPolarSpectrum n L M hN j d ≠ 0 → 0 < productDistance d := by
  rw [hasFullBlockDiversity_def]
  constructor
  · intro h d hd
    rw [splitPolarSpectrum_def, multiBlockWeightDistribution_eq_card_filter,
      Finset.card_ne_zero] at hd
    obtain ⟨c, hc⟩ := hd
    simp only [Finset.mem_filter, Set.Finite.mem_toFinset] at hc
    exact productDistance_pos_iff.mpr fun l ↦ hc.2 ▸ h c hc.1 l
  · intro h c hc l
    have hne : splitPolarSpectrum n L M hN j (blockWeightVec hN c) ≠ 0 := by
      rw [splitPolarSpectrum_def, multiBlockWeightDistribution_eq_card_filter,
        Finset.card_ne_zero]
      exact ⟨c, Finset.mem_filter.mpr ⟨(Set.Finite.mem_toFinset _).mpr hc, rfl⟩⟩
    exact (productDistance_pos_iff.mp (h _ hne)) l

/-- Under the full diversity criterion on channel `j`, `polarizedChannelErrorProb` achieves
diversity order `L`. -/
theorem polarizedChannelErrorProb_le_diversity_order {n L M : ℕ} (hN : L * M = 2 ^ n)
    {Es N0 : ℝ} (hEs : 0 < Es) (hN0 : 0 < N0) {j : Fin (2 ^ n)}
    (hdiv : HasFullBlockDiversity hN j) :
    polarizedChannelErrorProb hN Es N0 j ≤
      (∑ d ∈ Finset.Icc (polarSubcodeMinWeight n j) (2 ^ n),
        ∑ w ∈ (Fintype.piFinset fun _ : Fin L ↦ Finset.range (M + 1)).filter
            (fun w ↦ ∑ l : Fin L, w l = d),
          (splitPolarSpectrum n L M hN j w : ℝ) / (productDistance w : ℝ)) *
        (Es / N0) ^ (-(L : ℤ)) := by
  refine (polarizedChannelErrorProb_le_splitPolarSpectrum hN hEs.le hN0 j).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun d _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun w _ ↦ ?_
  by_cases hw : splitPolarSpectrum n L M hN j w = 0
  · simp [hw]
  · have hwpos : ∀ l : Fin L, 0 < (w l : ℝ) := fun l ↦ Nat.cast_pos.mpr
      (productDistance_pos_iff.mp
        ((hasFullBlockDiversity_iff_splitPolarSpectrum hN j).mp hdiv w hw) l)
    have hprod := prod_inv_one_add_le_prod_inv hwpos (div_pos hEs hN0)
    rw [← realProductDistance_cast] at hprod
    have hprod' : (∏ l : Fin L, (1 / ((w l : ℝ) * (Es / N0) + 1))) ≤
        (productDistance w : ℝ)⁻¹ * (Es / N0) ^ (-(L : ℤ)) := by
      simpa only [add_comm ((_ : ℝ) * (Es / N0)) 1] using hprod
    calc (splitPolarSpectrum n L M hN j w : ℝ) *
          ∏ l : Fin L, (1 / ((w l : ℝ) * (Es / N0) + 1))
        ≤ (splitPolarSpectrum n L M hN j w : ℝ) *
            ((productDistance w : ℝ)⁻¹ * (Es / N0) ^ (-(L : ℤ))) :=
          mul_le_mul_of_nonneg_left hprod' (Nat.cast_nonneg _)
      _ = ((splitPolarSpectrum n L M hN j w : ℝ) / (productDistance w : ℝ)) *
            (Es / N0) ^ (-(L : ℤ)) := by rw [← mul_assoc, ← div_eq_mul_inv]

/-- Under the full diversity criterion on every information channel `j ∈ A`, the SC block error
probability achieves diversity order `L`. -/
theorem scBlockErrorProb_le_diversity_order {n L M : ℕ} (hN : L * M = 2 ^ n)
    (A : Finset (Fin (2 ^ n))) {Es N0 : ℝ} (hEs : 0 < Es) (hN0 : 0 < N0)
    (hdiv : ∀ j ∈ A, HasFullBlockDiversity hN j) :
    scBlockErrorProb hN A Es N0 ≤
      (∑ j ∈ A, ∑ d ∈ Finset.Icc (polarSubcodeMinWeight n j) (2 ^ n),
        ∑ w ∈ (Fintype.piFinset fun _ : Fin L ↦ Finset.range (M + 1)).filter
            (fun w ↦ ∑ l : Fin L, w l = d),
          (splitPolarSpectrum n L M hN j w : ℝ) / (productDistance w : ℝ)) *
        (Es / N0) ^ (-(L : ℤ)) := by
  rw [scBlockErrorProb_def, Finset.sum_mul]
  refine (interleavedScBlockErrorProb_le_sum hN (Equiv.refl _) A Es N0).trans ?_
  refine Finset.sum_le_sum fun j hj ↦ ?_
  rw [← polarizedChannelErrorProb_def]
  exact polarizedChannelErrorProb_le_diversity_order hN hEs hN0 (hdiv j hj)

/-- For `L = 2` and `N = 2 ^ (n + 1)`, every upper-half polarized channel `2 ^ n ≤ r.1`
satisfies `HasFullBlockDiversity` (Lemma 3 / Section IV.B). -/
theorem hasFullBlockDiversity_two_of_two_pow_le {n : ℕ} (r : Fin (2 ^ (n + 1)))
    (hr : 2 ^ n ≤ r.1) :
    HasFullBlockDiversity (by ring : 2 * 2 ^ n = 2 ^ (n + 1)) r := by
  intro c hc l
  rcases blockWeightVec_polarCosetSubcode_eq_of_two_pow_le hr hc with ⟨hwt1, hwt2⟩
  have hpos : 0 < hammingNorm c :=
    hammingNorm_pos_iff.mpr fun h0 ↦ zero_notMem_polarCosetSubcode (n + 1) r (h0 ▸ hc)
  fin_cases l <;> [change 0 < blockWeightVec _ c 0; change 0 < blockWeightVec _ c 1] <;> omega

/-- Concrete `N = 16, L = 2` non-vacuity witness: upper-half channel `i = 9` (`r = ⟨8, _⟩`) has
full block diversity. -/
theorem hasFullBlockDiversity_sixteen_eight :
    HasFullBlockDiversity (by ring : 2 * 8 = 2 ^ 4) ⟨8, by decide⟩ :=
  hasFullBlockDiversity_two_of_two_pow_le (n := 3) ⟨8, by decide⟩ (by decide)

/-- Concrete `N = 16, L = 2` separation witness: channel `i = 1` (`r = ⟨0, _⟩`) fails full
block diversity since $A_{16}^{(1)}(1, 0) = 8 \ne 0$. -/
theorem not_hasFullBlockDiversity_sixteen_zero :
    ¬ HasFullBlockDiversity (by ring : 2 * 8 = 2 ^ 4) ⟨0, by decide⟩ := by
  rw [hasFullBlockDiversity_iff_splitPolarSpectrum]
  push Not
  have h := polarSplitWeight_sixteen_first_one_zero
  rw [polarSplitWeight_def] at h
  have h' : splitPolarSpectrum 4 2 8 (by ring) ⟨0, by decide⟩ ![1, 0] = 8 := h
  refine ⟨![1, 0], ?_, by simp [productDistance_apply]⟩
  rw [h']; decide

/-! ### 3. Theorem 2 Integrals, Decomposition, and Low-SNR Analysis (Section IV.A) -/

/-- Logarithmic per-block scaled spectrum
$V_N^{(i)}(\mathbf{d}) = \frac{1}{L} \ln A_N^{(i)}(\mathbf{d})$ (Theorem 2, line 305). -/
noncomputable def blockSpecLogScaled (L a : ℕ) : ℝ := (1 / (L : ℝ)) * Real.log (a : ℝ)

/-- Definitional formula for `blockSpecLogScaled`. -/
theorem blockSpecLogScaled_def (L : ℕ) :
    blockSpecLogScaled L = fun a : ℕ ↦ (1 / (L : ℝ)) * Real.log (a : ℝ) := by rfl

@[simp, grind =]
theorem blockSpecLogScaled_apply (L a : ℕ) :
    blockSpecLogScaled L a = (1 / (L : ℝ)) * Real.log (a : ℝ) := by rfl

/-- Exponentiating `blockSpecLogScaled L a` yields `a ^ (1 / L)` for `0 < L` and `1 ≤ a`. -/
theorem exp_blockSpecLogScaled {L a : ℕ} (_hL : 0 < L) (ha : 1 ≤ a) :
    Real.exp (blockSpecLogScaled L a) = (a : ℝ) ^ (1 / (L : ℝ)) := by
  rw [blockSpecLogScaled_apply, mul_comm, Real.rpow_def_of_pos (Nat.cast_pos.mpr ha)]

/-- **Eq. (20)** single-block exponential integral (lines 311–313):
$\int_0^\infty e^{V - t d} \frac{1}{\gamma} e^{-t / \gamma}\,dt = a^{1/L} / (1 + \gamma d)$. -/
theorem integral_exp_blockSpecLogScaled_mul {L a : ℕ} (hL : 0 < L) (ha : 1 ≤ a)
    {γ d : ℝ} (hγ : 0 < γ) (hd : 0 ≤ d) :
    ∫ t in Set.Ioi (0 : ℝ),
        Real.exp (blockSpecLogScaled L a - t * d) * ((1 / γ) * Real.exp (-t / γ)) =
      (a : ℝ) ^ (1 / (L : ℝ)) / (1 + γ * d) := by
  have hk : -(d + 1 / γ) < 0 := neg_neg_of_pos (by positivity)
  have hrew : (fun t : ℝ ↦ Real.exp (blockSpecLogScaled L a - t * d) *
        ((1 / γ) * Real.exp (-t / γ))) =
      fun t : ℝ ↦ (Real.exp (blockSpecLogScaled L a) / γ) * Real.exp (-(d + 1 / γ) * t) := by
    funext t
    calc Real.exp (blockSpecLogScaled L a - t * d) * ((1 / γ) * Real.exp (-t / γ))
        = (Real.exp (blockSpecLogScaled L a) / γ) *
            (Real.exp (-(t * d)) * Real.exp (-t / γ)) := by
          rw [sub_eq_add_neg, Real.exp_add]; ring
      _ = _ := by rw [← Real.exp_add]; congr 2; ring
  rw [hrew, integral_const_mul, integral_exp_mul_Ioi hk 0, exp_blockSpecLogScaled hL ha]
  simp only [mul_zero, Real.exp_zero]
  field_simp [hγ.ne']
  linarith

/-- **Eq. (20)** $L$-fold product identity (lines 311–313):
$\prod_{l=1}^L \int_0^\infty e^{V - t d_l} \frac{1}{\gamma} e^{-t/\gamma}\,dt =
a \prod_{l=1}^L (1 + \gamma d_l)^{-1}$. -/
theorem prod_integral_exp_blockSpecLogScaled_mul {L a : ℕ} (hL : 0 < L) (ha : 1 ≤ a)
    {γ : ℝ} (hγ : 0 < γ) (d : Fin L → ℝ) (hd : ∀ l : Fin L, 0 ≤ d l) :
    ∏ l : Fin L, ∫ t in Set.Ioi (0 : ℝ),
        Real.exp (blockSpecLogScaled L a - t * d l) * ((1 / γ) * Real.exp (-t / γ)) =
      (a : ℝ) * ∏ l : Fin L, (1 / (1 + γ * d l)) := by
  have hfac (l : Fin L) :
      ∫ t in Set.Ioi (0 : ℝ),
          Real.exp (blockSpecLogScaled L a - t * d l) * ((1 / γ) * Real.exp (-t / γ)) =
        (a : ℝ) ^ (1 / (L : ℝ)) * (1 / (1 + γ * d l)) := by
    rw [integral_exp_blockSpecLogScaled_mul hL ha hγ (hd l), mul_one_div]
  simp_rw [hfac, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _),
    one_div_mul_cancel (Nat.cast_ne_zero.mpr hL.ne'), Real.rpow_one]

/-- **Eq. (20)** applied to `polarizedChannelErrorProb` (lines 311–313): rewriting Corollary 1
over nonzero split polar spectrum terms as products of exponential integrals. -/
theorem polarizedChannelErrorProb_le_integral_eq20 {n L M : ℕ} (hN : L * M = 2 ^ n)
    {Es N0 : ℝ} (hEs : 0 < Es) (hN0 : 0 < N0) (j : Fin (2 ^ n)) :
    polarizedChannelErrorProb hN Es N0 j ≤
      ∑ d ∈ Finset.Icc (polarSubcodeMinWeight n j) (2 ^ n),
        ∑ w ∈ (Fintype.piFinset fun _ : Fin L ↦ Finset.range (M + 1)).filter
            (fun w ↦ ∑ l : Fin L, w l = d ∧ 0 < splitPolarSpectrum n L M hN j w),
          ∏ l : Fin L, ∫ t in Set.Ioi (0 : ℝ),
            Real.exp (blockSpecLogScaled L (splitPolarSpectrum n L M hN j w) -
                t * (w l : ℝ)) *
              ((1 / (Es / N0)) * Real.exp (-t / (Es / N0))) := by
  have hL : 0 < L :=
    Nat.pos_of_ne_zero fun h ↦ (pow_ne_zero n two_ne_zero) (by simpa [h] using hN.symm)
  refine (polarizedChannelErrorProb_le_splitPolarSpectrum hN hEs.le hN0 j).trans (le_of_eq ?_)
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  let W := (Fintype.piFinset fun _ : Fin L ↦ Finset.range (M + 1)).filter
    (fun w ↦ ∑ l : Fin L, w l = d)
  have hsub : W.filter (fun w ↦ 0 < splitPolarSpectrum n L M hN j w) =
      (Fintype.piFinset fun _ : Fin L ↦ Finset.range (M + 1)).filter
        (fun w ↦ ∑ l : Fin L, w l = d ∧ 0 < splitPolarSpectrum n L M hN j w) := by
    ext w; simp [W, and_assoc]
  rw [← hsub, ← Finset.sum_filter_ne_zero]
  have hfilt : W.filter (fun w ↦ (splitPolarSpectrum n L M hN j w : ℝ) *
        ∏ l : Fin L, (1 / ((w l : ℝ) * (Es / N0) + 1)) ≠ 0) =
      W.filter (fun w ↦ 0 < splitPolarSpectrum n L M hN j w) := by
    ext w; simp only [Finset.mem_filter, ne_eq, mul_eq_zero, Nat.cast_eq_zero, not_or]
    refine and_congr_right fun _ ↦ ⟨fun h ↦ Nat.pos_of_ne_zero h.1, fun h ↦ ⟨h.ne', ?_⟩⟩
    exact Finset.prod_ne_zero_iff.mpr fun l _ ↦
      one_div_ne_zero (ne_of_gt (by positivity [div_pos hEs hN0]))
  rw [hfilt]
  refine Finset.sum_congr rfl fun w hw ↦ ?_
  rw [prod_integral_exp_blockSpecLogScaled_mul hL (Finset.mem_filter.mp hw).2 (div_pos hEs hN0)
    (fun l ↦ (w l : ℝ)) (fun l ↦ Nat.cast_nonneg _)]
  congr 1; refine Finset.prod_congr rfl fun l _ ↦ ?_; ring_nf

/-- Exact interval split `I = I₁ + I₂` on `(0, ∞) = (0, γ] ∪ (γ, ∞)` (lines 316–321). -/
theorem integral_blockTail_eq_add (V : ℝ) {γ d : ℝ} (hγ : 0 < γ) (hd : 0 ≤ d) :
    ∫ t in Set.Ioi (0 : ℝ), (1 / γ) * Real.exp (V - t * (d + 1 / γ)) =
      (∫ t in (0 : ℝ)..γ, (1 / γ) * Real.exp (V - t * (d + 1 / γ))) +
        ∫ t in Set.Ioi γ, (1 / γ) * Real.exp (V - t * (d + 1 / γ)) := by
  have hk : -(d + 1 / γ) < 0 := neg_neg_of_pos (by positivity)
  have hrew : (fun t : ℝ ↦ (1 / γ) * Real.exp (V - t * (d + 1 / γ))) =
      fun t : ℝ ↦ (Real.exp V / γ) * Real.exp (-(d + 1 / γ) * t) := by
    funext t
    rw [sub_eq_add_neg, Real.exp_add, show -(t * (d + 1 / γ)) = -(d + 1 / γ) * t by ring]
    ring
  have hint0 : IntegrableOn (fun t : ℝ ↦ (1 / γ) * Real.exp (V - t * (d + 1 / γ)))
      (Set.Ioi 0) := by
    rw [hrew]; exact (integrableOn_exp_mul_Ioi hk 0).const_mul (Real.exp V / γ)
  exact (intervalIntegral.integral_interval_add_Ioi hint0
    (hint0.mono_set (Set.Ioi_subset_Ioi hγ.le))).symm

/-- Exact closed form for the low-SNR inner tail $I_1$ on `[0, γ]` (line 319):
$I_1(\gamma) = e^V (1 - e^{-(\gamma d + 1)}) / (\gamma d + 1)$. -/
theorem integral_blockTail_I1 (V : ℝ) {γ d : ℝ} (hγ : γ ≠ 0) (hγd : γ * d + 1 ≠ 0) :
    ∫ t in (0 : ℝ)..γ, (1 / γ) * Real.exp (V - t * (d + 1 / γ)) =
      Real.exp V * (1 - Real.exp (-(γ * d + 1))) / (γ * d + 1) := by
  let k : ℝ := d + 1 / γ
  have hk : k ≠ 0 := fun h0 ↦ hγd (by
    calc γ * d + 1 = γ * k := by simp only [k]; field_simp [hγ]
      _ = 0 := by rw [h0, mul_zero])
  have hrew : (fun t : ℝ ↦ (1 / γ) * Real.exp (V - t * (d + 1 / γ))) =
      fun t : ℝ ↦ (Real.exp V / γ) * Real.exp ((-k) * t) := by
    funext t; simp only [k]
    rw [sub_eq_add_neg, Real.exp_add, show -(t * (d + 1 / γ)) = -(d + 1 / γ) * t by ring]
    ring
  rw [hrew, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left (f := Real.exp) (neg_ne_zero.mpr hk),
    mul_zero, _root_.integral_exp, Real.exp_zero]
  have hmul : (-k) * γ = -(γ * d + 1) := by simp only [k]; field_simp [hγ]
  rw [hmul, smul_eq_mul]
  simp only [k, show d + 1 / γ = (γ * d + 1) / γ by field_simp [hγ]]
  field_simp [hγ, hγd]
  ring

/-- Exact closed form for the upper tail $I_2$ on `(γ, ∞)` (line 320):
$I_2(\gamma) = e^V e^{-(\gamma d + 1)} / (\gamma d + 1)$. -/
theorem integral_blockTail_I2 (V : ℝ) {γ d : ℝ} (hγ : 0 < γ) (hd : 0 ≤ d) :
    ∫ t in Set.Ioi γ, (1 / γ) * Real.exp (V - t * (d + 1 / γ)) =
      Real.exp V * Real.exp (-(γ * d + 1)) / (γ * d + 1) := by
  have hk : -(d + 1 / γ) < 0 := neg_neg_of_pos (by positivity)
  have hrew : (fun t : ℝ ↦ (1 / γ) * Real.exp (V - t * (d + 1 / γ))) =
      fun t : ℝ ↦ (Real.exp V / γ) * Real.exp (-(d + 1 / γ) * t) := by
    funext t
    rw [sub_eq_add_neg, Real.exp_add, show -(t * (d + 1 / γ)) = -(d + 1 / γ) * t by ring]
    ring
  rw [hrew, integral_const_mul, integral_exp_mul_Ioi hk γ]
  have hmul : -(d + 1 / γ) * γ = -(γ * d + 1) := by field_simp [hγ.ne']
  rw [hmul]
  field_simp [hγ.ne']

/-- Exact closed form for the right-hand side integral of Eq. (22) (lines 326–328):
$\int_\gamma^\infty \frac{1}{\gamma} e^{V t/\gamma - t (d + 1/\gamma)}\,dt =
\frac{\exp(-(\gamma d + 1 - V))}{\gamma d + 1 - V}$. -/
theorem integral_blockTail_eq22_rhs {V γ d : ℝ} (hγ : 0 < γ) (hpos : 0 < γ * d + 1 - V) :
    ∫ t in Set.Ioi γ, (1 / γ) * Real.exp (V * (t / γ) - t * (d + 1 / γ)) =
      Real.exp (-(γ * d + 1 - V)) / (γ * d + 1 - V) := by
  let m : ℝ := (γ * d + 1 - V) / γ
  have hm : -m < 0 := neg_neg_of_pos (div_pos hpos hγ)
  have hrew : (fun t : ℝ ↦ (1 / γ) * Real.exp (V * (t / γ) - t * (d + 1 / γ))) =
      fun t : ℝ ↦ (1 / γ) * Real.exp ((-m) * t) := by
    funext t; simp only [m]; congr 2; field_simp [hγ.ne']; ring
  rw [hrew, integral_const_mul, integral_exp_mul_Ioi hm γ]
  have hmul : (-m) * γ = -(γ * d + 1 - V) := by simp only [m]; field_simp [hγ.ne']
  rw [hmul]; simp only [m]; field_simp [hγ.ne', hpos.ne']

/-- **Eq. (22) integral inequality** (line 326): under `0 < γ`, `0 ≤ V`, and
`0 < γ * d + 1 - V` (line 333), replacing $V$ by $V t / \gamma$ on $(\gamma, \infty)$ upper-bounds
$I_2$. -/
theorem integral_blockTail_I2_le_eq22 {V γ d : ℝ} (hγ : 0 < γ) (hV : 0 ≤ V)
    (hpos : 0 < γ * d + 1 - V) :
    ∫ t in Set.Ioi γ, (1 / γ) * Real.exp (V - t * (d + 1 / γ)) ≤
      ∫ t in Set.Ioi γ, (1 / γ) * Real.exp (V * (t / γ) - t * (d + 1 / γ)) := by
  have hk : -(d + 1 / γ) < 0 := by
    have : γ * d + 1 = γ * (d + 1 / γ) := by field_simp [hγ.ne']
    nlinarith
  let m : ℝ := (γ * d + 1 - V) / γ
  have hm : -m < 0 := neg_neg_of_pos (div_pos hpos hγ)
  have hint_lhs : IntegrableOn (fun t : ℝ ↦ (1 / γ) * Real.exp (V - t * (d + 1 / γ)))
      (Set.Ioi γ) := by
    have hrew : (fun t : ℝ ↦ (1 / γ) * Real.exp (V - t * (d + 1 / γ))) =
        fun t : ℝ ↦ (Real.exp V / γ) * Real.exp (-(d + 1 / γ) * t) := by
      funext t
      rw [sub_eq_add_neg, Real.exp_add, show -(t * (d + 1 / γ)) = -(d + 1 / γ) * t by ring]
      ring
    rw [hrew]; exact (integrableOn_exp_mul_Ioi hk γ).const_mul (Real.exp V / γ)
  have hint_rhs : IntegrableOn (fun t : ℝ ↦ (1 / γ) * Real.exp (V * (t / γ) - t * (d + 1 / γ)))
      (Set.Ioi γ) := by
    have hrew : (fun t : ℝ ↦ (1 / γ) * Real.exp (V * (t / γ) - t * (d + 1 / γ))) =
        fun t : ℝ ↦ (1 / γ) * Real.exp ((-m) * t) := by
      funext t; simp only [m]; congr 2; field_simp [hγ.ne']; ring
    rw [hrew]; exact (integrableOn_exp_mul_Ioi hm γ).const_mul (1 / γ)
  refine setIntegral_mono_on hint_lhs hint_rhs measurableSet_Ioi fun t ht ↦ ?_
  have h1le : 1 ≤ t / γ := (one_le_div hγ).mpr (Set.mem_Ioi.mp ht).le
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  nlinarith [le_mul_of_one_le_right hV h1le]

/-- **Eq. (22)** (lines 324–328): closed-form upper bound
$I_2 \le \exp(-(\gamma d + 1 - V)) / (\gamma d + 1 - V)$ under `0 < γ`, `0 ≤ V`, and
`0 < γ * d + 1 - V`. -/
theorem integral_blockTail_I2_le {V γ d : ℝ} (hγ : 0 < γ) (hV : 0 ≤ V)
    (hpos : 0 < γ * d + 1 - V) :
    ∫ t in Set.Ioi γ, (1 / γ) * Real.exp (V - t * (d + 1 / γ)) ≤
      Real.exp (-(γ * d + 1 - V)) / (γ * d + 1 - V) :=
  (integral_blockTail_I2_le_eq22 hγ hV hpos).trans_eq (integral_blockTail_eq22_rhs hγ hpos)

/-- **Low-SNR limit of $I_1$**: as $\gamma \to 0^+$,
$I_1(\gamma) \to e^V (1 - e^{-1}) > 0$, refuting the omission $I_1 \approx 0$ at line 323. -/
theorem tendsto_blockTail_I1 (V d : ℝ) :
    Filter.Tendsto
        (fun γ : ℝ ↦ ∫ t in (0 : ℝ)..γ, (1 / γ) * Real.exp (V - t * (d + 1 / γ)))
        (𝓝[>] (0 : ℝ)) (𝓝 (Real.exp V * (1 - Real.exp (-1)))) ∧
      0 < Real.exp V * (1 - Real.exp (-1)) := by
  let g : ℝ → ℝ := fun γ ↦ Real.exp V * (1 - Real.exp (-(γ * d + 1))) / (γ * d + 1)
  have hlim_val : g 0 = Real.exp V * (1 - Real.exp (-1)) := by simp [g]
  have hcont : ContinuousAt g 0 :=
    (continuousAt_const.mul (continuousAt_const.sub ((Real.continuous_exp.continuousAt).comp
      (((continuousAt_id.mul continuousAt_const).add continuousAt_const).neg)))).div
        ((continuousAt_id.mul continuousAt_const).add continuousAt_const) (by simp)
  have hev : (fun γ : ℝ ↦ ∫ t in (0 : ℝ)..γ, (1 / γ) * Real.exp (V - t * (d + 1 / γ)))
      =ᶠ[𝓝[>] (0 : ℝ)] g := by
    filter_upwards [Ioo_mem_nhdsGT (div_pos zero_lt_one (by positivity : 0 < |d| + 1))] with γ hγ
    have hγd : 0 < γ * d + 1 := by
      have habs : -(γ * |d|) ≤ γ * d := by nlinarith [neg_abs_le d, hγ.1]
      have h1 : γ * |d| < γ * (|d| + 1) := by nlinarith [hγ.1]
      have h2 : γ * (|d| + 1) < 1 := (lt_div_iff₀ (by positivity : 0 < |d| + 1)).mp hγ.2
      linarith
    exact integral_blockTail_I1 V hγ.1.ne' hγd.ne'
  refine ⟨?_, mul_pos (Real.exp_pos V) (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num)))⟩
  rw [← hlim_val]
  exact (hcont.tendsto.mono_left nhdsWithin_le_nhds).congr' hev.symm

/-- The Theorem 2 right-hand side expression (Eq. (19), lines 301–305), summed over nonzero
split polar spectrum patterns `w` (where `V_N^{(i)}(w) = (1/L) ln A_N^{(i)}(w)` is finite). -/
noncomputable def theorem3ApproxBound (n L M : ℕ) (hN : L * M = 2 ^ n) (Es N0 : ℝ)
    (j : Fin (2 ^ n)) : ℝ :=
  ∑ d ∈ Finset.Icc (polarSubcodeMinWeight n j) (2 ^ n),
    ∑ w ∈ (Fintype.piFinset fun _ : Fin L ↦ Finset.range (M + 1)).filter
        (fun w ↦ ∑ l : Fin L, w l = d ∧ 0 < splitPolarSpectrum n L M hN j w),
      (splitPolarSpectrum n L M hN j w : ℝ) *
        ∏ l : Fin L,
          Real.exp (-((w l : ℝ) * (Es / N0) + 1)) /
            (1 + (w l : ℝ) * (Es / N0) -
              blockSpecLogScaled L (splitPolarSpectrum n L M hN j w))

/-- Definitional formula for `theorem3ApproxBound`. -/
theorem theorem3ApproxBound_def (n L M : ℕ) (hN : L * M = 2 ^ n) (Es N0 : ℝ)
    (j : Fin (2 ^ n)) :
    theorem3ApproxBound n L M hN Es N0 j =
      ∑ d ∈ Finset.Icc (polarSubcodeMinWeight n j) (2 ^ n),
        ∑ w ∈ (Fintype.piFinset fun _ : Fin L ↦ Finset.range (M + 1)).filter
            (fun w ↦ ∑ l : Fin L, w l = d ∧ 0 < splitPolarSpectrum n L M hN j w),
          (splitPolarSpectrum n L M hN j w : ℝ) *
            ∏ l : Fin L,
              Real.exp (-((w l : ℝ) * (Es / N0) + 1)) /
                (1 + (w l : ℝ) * (Es / N0) -
                  blockSpecLogScaled L (splitPolarSpectrum n L M hN j w)) := by rfl

private lemma three_tenths_lt_gaussianQ_two_fifths : (3 / 10 : ℝ) < gaussianQ (2 / 5) := by
  have hsplit : (gaussianReal 0 1).real (Set.Ioi 0) =
      (gaussianReal 0 1).real (Set.Ioc 0 (2 / 5)) +
        (gaussianReal 0 1).real (Set.Ioi (2 / 5)) := by
    rw [← measureReal_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi,
      Set.Ioc_union_Ioi_eq_Ioi (by norm_num)]
  rw [← gaussianQ_eq_measureReal_Ioi, gaussianQ_zero, ← gaussianQ_eq_measureReal_Ioi] at hsplit
  have hmeas : (gaussianReal 0 1).real (Set.Ioc 0 (2 / 5)) =
      ∫ t in Set.Ioc (0 : ℝ) (2 / 5), gaussianPDFReal 0 1 t := by
    rw [Measure.real, gaussianReal_apply_eq_integral 0 one_ne_zero (Set.Ioc 0 (2 / 5)),
      ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioc fun _ _ ↦
        gaussianPDFReal_nonneg _ _ _)]
  have hint_const : IntegrableOn (fun _ : ℝ ↦ (Real.sqrt (2 * Real.pi))⁻¹)
      (Set.Ioc 0 (2 / 5)) :=
    integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top.ne)
  have hle_int : ∫ t in Set.Ioc (0 : ℝ) (2 / 5), gaussianPDFReal 0 1 t ≤
      (2 / 5 : ℝ) * (Real.sqrt (2 * Real.pi))⁻¹ := by
    calc ∫ t in Set.Ioc (0 : ℝ) (2 / 5), gaussianPDFReal 0 1 t
        ≤ ∫ _ in Set.Ioc (0 : ℝ) (2 / 5), (Real.sqrt (2 * Real.pi))⁻¹ := by
          refine setIntegral_mono_on (integrable_gaussianPDFReal 0 1).integrableOn hint_const
            measurableSet_Ioc fun t _ ↦ ?_
          rw [gaussianPDFReal_def]; simp only [NNReal.coe_one, mul_one, sub_zero]
          exact mul_le_of_le_one_right (by positivity)
            (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg t]))
      _ = (2 / 5 : ℝ) * (Real.sqrt (2 * Real.pi))⁻¹ := by
          rw [setIntegral_const, Real.volume_real_Ioc_of_le (by norm_num), sub_zero, smul_eq_mul]
  have hinv_lt : (Real.sqrt (2 * Real.pi))⁻¹ < 1 / 2 := by
    rw [one_div]
    exact inv_strictAnti₀ (by norm_num) (Real.lt_sqrt_of_sq_lt (by linarith [Real.pi_gt_three]))
  have hmass_lt : (gaussianReal 0 1).real (Set.Ioc 0 (2 / 5)) < 1 / 5 := by
    rw [hmeas]
    exact hle_int.trans_lt ((mul_lt_mul_of_pos_left hinv_lt (by norm_num)).trans_eq (by norm_num))
  linarith

/-- **Counterexample to Theorem 2 as an upper bound** (Section IV.A, lines 301–306 & 323):
for $n = 1, L = 2, M = 1, j = \langle 1, \cdot \rangle$ ($N = 2, i = 2$) and $E_s = 1, N_0 = 100$,
`theorem3ApproxBound < polarizedChannelErrorProb`. -/
theorem theorem3_counterexample :
    let hN : 2 * 1 = 2 ^ 1 := by decide
    theorem3ApproxBound 1 2 1 hN 1 100 ⟨1, by decide⟩ <
      polarizedChannelErrorProb hN 1 100 ⟨1, by decide⟩ := by
  intro hN
  have hvec_one (u : Fin (2 ^ 1) → ZMod 2) (hu0 : u ⟨0, by decide⟩ = 0)
      (hu1 : u ⟨1, by decide⟩ = 1) : u ᵥ* polarMatrix 1 = (1 : Fin (2 ^ 1) → ZMod 2) := by
    ext k; rw [Matrix.vecMul, dotProduct]
    change ∑ i : Fin 2, u ⟨i.1, i.2⟩ * polarMatrix 1 ⟨i.1, i.2⟩ k =
      (1 : Fin (2 ^ 1) → ZMod 2) k
    rw [Fin.sum_univ_two]
    simp only [Fin.val_zero, Fin.val_one]
    rw [polarMatrix_one, polarMatrix_one, hu0, hu1]
    fin_cases k <;> simp [arikanKernel_apply]
  have hj_coset : (Set.toFinite (polarCosetSubcode 1 ⟨1, by decide⟩)).toFinset =
      {(1 : Fin (2 ^ 1) → ZMod 2)} := by
    ext x
    rw [Set.Finite.mem_toFinset, mem_polarCosetSubcode_iff_exists_vecMul, Finset.mem_singleton]
    constructor
    · rintro ⟨u, hu0, hu1, rfl⟩; exact hvec_one u (hu0 ⟨0, by decide⟩ (by decide)) hu1
    · rintro rfl
      refine ⟨fun r ↦ if r.1 = 0 then 0 else 1, fun r hr ↦ ?_, by decide, hvec_one _ rfl rfl⟩
      fin_cases r <;> [rfl; simp at hr]
  have h1_mem : (1 : Fin (2 ^ 1) → ZMod 2) ∈ polarCosetSubcode 1 ⟨1, by decide⟩ := by
    rw [← Set.Finite.mem_toFinset (Set.toFinite _), hj_coset, Finset.mem_singleton]
  have h1_wt : hammingNorm (1 : Fin (2 ^ 1) → ZMod 2) = 2 := by decide
  have hminwt : polarSubcodeMinWeight 1 ⟨1, by decide⟩ = 2 := by
    refine le_antisymm ((polarSubcodeMinWeight_le_of_mem h1_mem).trans_eq h1_wt) ?_
    obtain ⟨x, hx, hxwt⟩ := exists_mem_polarCosetSubcode_hammingNorm_eq 1 ⟨1, by decide⟩
    have hx1 : x = 1 := by
      rwa [← Set.Finite.mem_toFinset (Set.toFinite _), hj_coset, Finset.mem_singleton] at hx
    rw [← hxwt, hx1, h1_wt]
  have hbwt1 : blockWeightVec hN (1 : Fin (2 ^ 1) → ZMod 2) = ![1, 1] := by
    have hslice (l : Fin 2) :
        blockSlice hN (1 : Fin (2 ^ 1) → ZMod 2) l = (1 : Fin 1 → ZMod 2) := by
      ext m; simp [blockSlice_apply]
    ext l
    rw [blockWeightVec_apply, hslice l]
    fin_cases l <;> decide
  have hspec_val : splitPolarSpectrum 1 2 1 hN ⟨1, by decide⟩ ![1, 1] = 1 := by
    rw [splitPolarSpectrum_def, multiBlockWeightDistribution_eq_card_filter, hj_coset,
      Finset.filter_singleton, ite_eq_left_iff.mpr fun h ↦ absurd hbwt1 h,
      Finset.card_singleton]
  have hfilter_eq : (Fintype.piFinset fun _ : Fin 2 ↦ Finset.range (1 + 1)).filter
      (fun w ↦ ∑ l : Fin 2, w l = 2 ∧ 0 < splitPolarSpectrum 1 2 1 hN ⟨1, by decide⟩ w) =
      {![1, 1]} := by
    ext w
    simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range, Finset.mem_singleton]
    refine ⟨fun ⟨hrng, hsum, _⟩ ↦ ?_, fun h ↦ h ▸ ⟨fun l ↦ by fin_cases l <;> decide,
      by decide, by rw [hspec_val]; decide⟩⟩
    have h0 := hrng 0; have h1 := hrng 1; rw [Fin.sum_univ_two] at hsum
    ext l; fin_cases l <;> [change w 0 = 1; change w 1 = 1] <;> omega
  have hexp_two : (4 : ℝ) ≤ Real.exp 2 := by
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith
  have happrox_lt : theorem3ApproxBound 1 2 1 hN 1 100 ⟨1, by decide⟩ < 1 / 4 := by
    rw [theorem3ApproxBound_def, hminwt, show Finset.Icc 2 (2 ^ 1) = {2} by decide,
      Finset.sum_singleton, hfilter_eq, Finset.sum_singleton, hspec_val]
    simp only [Nat.cast_one, one_mul, blockSpecLogScaled_apply, Real.log_one, mul_zero, sub_zero,
      Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hfac : Real.exp (-(1 / 100 + 1 : ℝ)) / (1 + (1 / 100 : ℝ)) < Real.exp (-1) :=
      (div_lt_div_of_pos_left (Real.exp_pos _) zero_lt_one (by norm_num)).trans_le (by simp)
    have hexp_neg2 : Real.exp (-2 : ℝ) ≤ 1 / 4 := by
      rw [Real.exp_neg, inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hexp_two
    calc _ < Real.exp (-1) * Real.exp (-1) := mul_self_lt_mul_self (by positivity) hfac
      _ = Real.exp (-2) := by rw [← Real.exp_add]; norm_num
      _ ≤ 1 / 4 := hexp_neg2
  let g : (Fin 2 → ℝ) → ℝ := fun α ↦
    gaussianQ (2 / 5) * ∏ l : Fin 2, (Set.Ioc (0 : ℝ) 2).indicator (fun _ ↦ (1 : ℝ)) (α l)
  have hint_g : Integrable g (rayleighBlockMeasure 2) := by
    rw [rayleighBlockMeasure_def]
    exact Integrable.const_mul (Integrable.fintype_prod fun _ ↦
      (integrable_const (1 : ℝ)).indicator measurableSet_Ioc) _
  have hpoint (α : Fin 2 → ℝ) :
      g α ≤ condPolarizedErrorProb hN (Equiv.refl _) 1 100 α ⟨1, by decide⟩ := by
    by_cases hα : ∀ l : Fin 2, α l ∈ Set.Ioc (0 : ℝ) 2
    · rw [show g α = gaussianQ (2 / 5) by
        simp [g, Set.indicator_of_mem (hα 0), Set.indicator_of_mem (hα 1)]]
      have hd_one : ∀ l : Fin 2, blockHammingDistVec hN 0 (1 : Fin (2 ^ 1) → ZMod 2) l = 1 :=
        fun l ↦ by rw [blockHammingDistVec_zero_left, hbwt1]; fin_cases l <;> rfl
      have hsum_pos : 0 < ∑ l : Fin 2,
          (α l) ^ 2 * (blockHammingDistVec hN 0 (1 : Fin (2 ^ 1) → ZMod 2) l : ℝ) := by
        simp_rw [hd_one, Nat.cast_one, mul_one, Fin.sum_univ_two]
        exact add_pos (sq_pos_of_pos (hα 0).1) (sq_pos_of_pos (hα 1).1)
      have harg_le : Real.sqrt (2 * (1 / 100 : ℝ) * ∑ l : Fin 2,
            (α l) ^ 2 * (blockHammingDistVec hN 0 (1 : Fin (2 ^ 1) → ZMod 2) l : ℝ)) ≤ 2 / 5 := by
        refine Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩
        simp_rw [hd_one, Nat.cast_one, mul_one, Fin.sum_univ_two]
        nlinarith [(hα 0).1, (hα 0).2, (hα 1).1, (hα 1).2]
      have hpep_ge : gaussianQ (2 / 5) ≤ condPEP hN 1 100 α 0 (1 : Fin (2 ^ 1) → ZMod 2) := by
        rw [condPEP_eq_gaussianQ hN zero_lt_one (by norm_num) α 0 1 hsum_pos]
        exact antitone_gaussianQ harg_le
      have hsub : pairwiseErrorSet hN 1 α 0 (1 : Fin (2 ^ 1) → ZMod 2) ⊆
          polarizedBitErrorSet hN (Equiv.refl _) 1 100 α ⟨1, by decide⟩ := by
        intro y hy
        rw [mem_pairwiseErrorSet_iff] at hy
        rw [mem_polarizedBitErrorSet_iff, polarizedLikelihood_def, polarizedLikelihood_def]
        have hw0 : Unique { w : Fin (2 ^ 1) → ZMod 2 //
            (∀ r : Fin (2 ^ 1), r.1 < 1 → w r = 0) ∧ w ⟨1, by decide⟩ = 0 } :=
          ⟨⟨⟨0, fun _ _ ↦ rfl, rfl⟩⟩, fun w ↦ Subtype.ext (funext fun r ↦ by
            fin_cases r <;> [exact w.2.1 ⟨0, by decide⟩ (by decide); exact w.2.2])⟩
        have hw1 : Unique { w : Fin (2 ^ 1) → ZMod 2 //
            (∀ r : Fin (2 ^ 1), r.1 < 1 → w r = 0) ∧ w ⟨1, by decide⟩ = 1 } :=
          ⟨⟨⟨fun r ↦ if r.1 = 0 then 0 else 1,
              fun r hr ↦ by fin_cases r <;> [rfl; simp at hr], rfl⟩⟩,
            fun w ↦ Subtype.ext (funext fun r ↦ by
              fin_cases r <;> [exact w.2.1 ⟨0, by decide⟩ (by decide); exact w.2.2])⟩
        have hw0_eq (w : { w : Fin (2 ^ 1) → ZMod 2 //
            (∀ r : Fin (2 ^ 1), r.1 < (⟨1, by decide⟩ : Fin (2 ^ 1)).1 →
              w r = (0 : Fin (2 ^ 1) → ZMod 2) r) ∧ w ⟨1, by decide⟩ = 0 }) : w.1 = 0 :=
          funext fun r ↦ by
            fin_cases r <;> [exact w.2.1 ⟨0, by decide⟩ (by decide); exact w.2.2]
        have hw1_eq (w : { w : Fin (2 ^ 1) → ZMod 2 //
            (∀ r : Fin (2 ^ 1), r.1 < (⟨1, by decide⟩ : Fin (2 ^ 1)).1 →
              w r = (0 : Fin (2 ^ 1) → ZMod 2) r) ∧ w ⟨1, by decide⟩ = 1 }) :
            w.1 = fun r ↦ if r.1 = 0 then 0 else 1 :=
          funext fun r ↦ by
            fin_cases r <;> [exact w.2.1 ⟨0, by decide⟩ (by decide); exact w.2.2]
        rw [Fintype.sum_unique, Fintype.sum_unique, hw0_eq _, hw1_eq _, Matrix.zero_vecMul,
          hvec_one (fun r ↦ if r.1 = 0 then 0 else 1) rfl rfl,
          interleavedWord_refl, interleavedWord_refl]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [condChannelDensity_def, condChannelDensity_def]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        simp only [Fin.prod_univ_two, Fin.prod_univ_one, ← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        simp only [Fin.sum_univ_two, Fin.sum_univ_one] at hy
        linarith
      exact hpep_ge.trans
        (by rw [condPEP_def, condPolarizedErrorProb_def]; exact measureReal_mono hsub)
    · push Not at hα
      obtain ⟨l₀, hl₀⟩ := hα
      have hg0 : g α = 0 := by
        simp only [g, mul_eq_zero]; right
        exact Finset.prod_eq_zero (Finset.mem_univ l₀) (Set.indicator_of_notMem hl₀ _)
      rw [hg0, condPolarizedErrorProb_def]; exact measureReal_nonneg
  have hray_mass : (15 / 16 : ℝ) ≤ unitRayleighMeasure.real (Set.Ioc 0 2) := by
    have hadd := measureReal_union (μ := unitRayleighMeasure)
      (s₁ := Set.Ioc 0 2) (s₂ := Set.Ioi 2) Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
    rw [Set.Ioc_union_Ioi_eq_Ioi (by norm_num), unitRayleighMeasure_def,
      measureReal_Ioi_rayleighMeasure unitRayleighScale_pos (le_refl 0),
      measureReal_Ioi_rayleighMeasure unitRayleighScale_pos (by norm_num),
      unitRayleighScale_def] at hadd
    have h4 : Real.exp (-(2 : ℝ) ^ 2 / (2 * (1 / √2) ^ 2)) = Real.exp (-4) := by
      congr 1; have hsq : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt zero_le_two
      field_simp; rw [hsq]; norm_num
    have h0 : Real.exp (-(0 : ℝ) ^ 2 / (2 * (1 / √2) ^ 2)) = 1 := by simp
    rw [h0, h4] at hadd
    have hexp4 : Real.exp (-4 : ℝ) ≤ 1 / 16 := by
      rw [Real.exp_neg, inv_eq_one_div]; refine one_div_le_one_div_of_le (by norm_num) ?_
      rw [show (4 : ℝ) = 2 + 2 by norm_num, Real.exp_add]; nlinarith
    rw [unitRayleighMeasure_def, unitRayleighScale_def]
    linarith
  have hprob_gt : (1 / 4 : ℝ) < polarizedChannelErrorProb hN 1 100 ⟨1, by decide⟩ := by
    rw [polarizedChannelErrorProb_def, interleavedPolarizedErrorProb_def]
    have hmono := integral_mono hint_g
      (integrable_condPolarizedErrorProb hN (Equiv.refl _) 1 100 ⟨1, by decide⟩) hpoint
    have hg_int : ∫ α, g α ∂rayleighBlockMeasure 2 =
        gaussianQ (2 / 5) * (unitRayleighMeasure.real (Set.Ioc 0 2)) ^ 2 := by
      simp only [g, integral_const_mul, rayleighBlockMeasure_def]
      rw [integral_fintype_prod_eq_pow
          (fun x ↦ (Set.Ioc (0 : ℝ) 2).indicator (fun _ ↦ (1 : ℝ)) x),
        Fintype.card_fin, show (fun _ : ℝ ↦ (1 : ℝ)) = 1 from rfl,
        integral_indicator_one measurableSet_Ioc]
    rw [hg_int] at hmono
    have hsq_ge : (225 / 256 : ℝ) ≤ (unitRayleighMeasure.real (Set.Ioc 0 2)) ^ 2 := by
      nlinarith [measureReal_nonneg (μ := unitRayleighMeasure) (s := Set.Ioc (0 : ℝ) 2)]
    calc (1 / 4 : ℝ) < (3 / 10 : ℝ) * (225 / 256 : ℝ) := by norm_num
      _ < gaussianQ (2 / 5) * (225 / 256 : ℝ) :=
          mul_lt_mul_of_pos_right three_tenths_lt_gaussianQ_two_fifths (by norm_num)
      _ ≤ gaussianQ (2 / 5) * (unitRayleighMeasure.real (Set.Ioc 0 2)) ^ 2 :=
          mul_le_mul_of_nonneg_left hsq_ge (gaussianQ_pos _).le
      _ ≤ _ := hmono
  exact happrox_lt.trans hprob_gt

/-! ### 4. Polarized Diversity Weight (PDW) and Example 1 (Section IV.A) -/

/-- Nonempty candidate finset of minimum-weight block partitions $\mathbf{d}$ with
$\sum_{l=1}^L d_l = d_{\min}^{(i)}$ and $0 < A_N^{(i)}(\mathbf{d})$. -/
noncomputable def minWeightBlockPatterns (n L M : ℕ) (hN : L * M = 2 ^ n) (j : Fin (2 ^ n)) :
    Finset (Fin L → ℕ) :=
  (Fintype.piFinset fun _ : Fin L ↦ Finset.range (M + 1)).filter
    (fun d ↦ ∑ l : Fin L, d l = polarSubcodeMinWeight n j ∧
      0 < splitPolarSpectrum n L M hN j d)

/-- Definitional formula for `minWeightBlockPatterns`. -/
theorem minWeightBlockPatterns_def (n L M : ℕ) (hN : L * M = 2 ^ n) (j : Fin (2 ^ n)) :
    minWeightBlockPatterns n L M hN j =
      (Fintype.piFinset fun _ : Fin L ↦ Finset.range (M + 1)).filter
        (fun d ↦ ∑ l : Fin L, d l = polarSubcodeMinWeight n j ∧
          0 < splitPolarSpectrum n L M hN j d) := by rfl

/-- Membership characterization for `minWeightBlockPatterns`. -/
@[simp, grind =]
theorem mem_minWeightBlockPatterns_iff {n L M : ℕ} {hN : L * M = 2 ^ n} {j : Fin (2 ^ n)}
    {d : Fin L → ℕ} :
    d ∈ minWeightBlockPatterns n L M hN j ↔
      (∀ l : Fin L, d l ≤ M) ∧ ∑ l : Fin L, d l = polarSubcodeMinWeight n j ∧
        0 < splitPolarSpectrum n L M hN j d := by
  simp [minWeightBlockPatterns_def]

/-- `minWeightBlockPatterns n L M hN j` is nonempty for all valid parameters. -/
theorem minWeightBlockPatterns_nonempty (n L M : ℕ) (hN : L * M = 2 ^ n) (j : Fin (2 ^ n)) :
    (minWeightBlockPatterns n L M hN j).Nonempty := by
  obtain ⟨x, hx, hxwt⟩ := exists_mem_polarCosetSubcode_hammingNorm_eq n j
  refine ⟨blockWeightVec hN x, mem_minWeightBlockPatterns_iff.mpr
    ⟨fun l ↦ blockWeightVec_le hN x l, (sum_blockWeightVec hN x).trans hxwt, ?_⟩⟩
  rw [splitPolarSpectrum_def, multiBlockWeightDistribution_eq_card_filter, Finset.card_pos]
  exact ⟨x, Finset.mem_filter.mpr ⟨(Set.Finite.mem_toFinset _).mpr hx, rfl⟩⟩

/-- Unsimplified logarithmic metric from Section IV.A (lines 338–341). -/
noncomputable def blockLogUpperMetric (n L M : ℕ) (hN : L * M = 2 ^ n) (Es N0 : ℝ)
    (j : Fin (2 ^ n)) : ℝ :=
  (minWeightBlockPatterns n L M hN j).sup' (minWeightBlockPatterns_nonempty n L M hN j)
    fun d ↦ Real.log (splitPolarSpectrum n L M hN j d : ℝ) -
      (polarSubcodeMinWeight n j : ℝ) * (Es / N0) -
      ∑ l : Fin L, Real.log (1 + (d l : ℝ) * (Es / N0) -
        blockSpecLogScaled L (splitPolarSpectrum n L M hN j d))

/-- Definitional formula for `blockLogUpperMetric`. -/
theorem blockLogUpperMetric_def (n L M : ℕ) (hN : L * M = 2 ^ n) (Es N0 : ℝ)
    (j : Fin (2 ^ n)) :
    blockLogUpperMetric n L M hN Es N0 j =
      (minWeightBlockPatterns n L M hN j).sup' (minWeightBlockPatterns_nonempty n L M hN j)
        fun d ↦ Real.log (splitPolarSpectrum n L M hN j d : ℝ) -
          (polarSubcodeMinWeight n j : ℝ) * (Es / N0) -
          ∑ l : Fin L, Real.log (1 + (d l : ℝ) * (Es / N0) -
            blockSpecLogScaled L (splitPolarSpectrum n L M hN j d)) := by rfl

/-- **Polarized diversity weight (PDW)** (Metric 1, Eq. (24), lines 346–356):
$\mathrm{PDW}_N^{(i)} = \max_{\mathbf{d},\,\sum_l d_l = d_{\min}^{(i)}}
[\ln A_N^{(i)}(\mathbf{d}) - d_{\min}^{(i)} E_s/N_0]$. -/
noncomputable def blockPdwScore (n L M : ℕ) (hN : L * M = 2 ^ n) (Es N0 : ℝ)
    (j : Fin (2 ^ n)) : ℝ :=
  (minWeightBlockPatterns n L M hN j).sup' (minWeightBlockPatterns_nonempty n L M hN j)
    fun d ↦ Real.log (splitPolarSpectrum n L M hN j d : ℝ) -
      (polarSubcodeMinWeight n j : ℝ) * (Es / N0)

/-- Definitional formula for `blockPdwScore`. -/
theorem blockPdwScore_def (n L M : ℕ) (hN : L * M = 2 ^ n) (Es N0 : ℝ) (j : Fin (2 ^ n)) :
    blockPdwScore n L M hN Es N0 j =
      (minWeightBlockPatterns n L M hN j).sup' (minWeightBlockPatterns_nonempty n L M hN j)
        fun d ↦ Real.log (splitPolarSpectrum n L M hN j d : ℝ) -
          (polarSubcodeMinWeight n j : ℝ) * (Es / N0) := by rfl

/-- Log-sum-exp sandwich on any nonempty finset `s` (line 344):
$\max_{k \in s} f(k) \le \ln \sum_{k \in s} e^{f(k)} \le \max_{k \in s} f(k) + \ln |s|$. -/
theorem sup'_le_log_sum_exp_le {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (f : ι → ℝ) :
    s.sup' hs f ≤ Real.log (∑ i ∈ s, Real.exp (f i)) ∧
      Real.log (∑ i ∈ s, Real.exp (f i)) ≤ s.sup' hs f + Real.log (s.card : ℝ) := by
  have hshift := Finset.log_sum_exp_eq_add_log_sum_exp_sub s hs f (s.sup' hs f)
  have h1 : 1 ≤ ∑ i ∈ s, Real.exp (f i - s.sup' hs f) := Finset.one_le_sum_exp_sub_sup' s hs f
  have hcard := Finset.sum_exp_sub_sup'_le_card s hs f
  rw [hshift]
  exact ⟨by linarith [Real.log_nonneg h1], by linarith [Real.log_le_log (by linarith) hcard]⟩

/-- Log-sum-exp sandwich for the minimum-weight partial sum of the Theorem 2 expression
(lines 336–344) in terms of `-(L : ℝ) + blockLogUpperMetric`. -/
theorem log_minWeight_theorem3Approx_sandwich {n L M : ℕ} (hN : L * M = 2 ^ n)
    {Es N0 : ℝ} {j : Fin (2 ^ n)}
    (hpos : ∀ d ∈ minWeightBlockPatterns n L M hN j, ∀ l : Fin L,
      0 < 1 + (d l : ℝ) * (Es / N0) -
        blockSpecLogScaled L (splitPolarSpectrum n L M hN j d)) :
    let S := minWeightBlockPatterns n L M hN j;
    let T : ℝ := ∑ d ∈ S, (splitPolarSpectrum n L M hN j d : ℝ) *
      ∏ l : Fin L, Real.exp (-((d l : ℝ) * (Es / N0) + 1)) /
        (1 + (d l : ℝ) * (Es / N0) -
          blockSpecLogScaled L (splitPolarSpectrum n L M hN j d));
    -(L : ℝ) + blockLogUpperMetric n L M hN Es N0 j ≤ Real.log T ∧
      Real.log T ≤ -(L : ℝ) + blockLogUpperMetric n L M hN Es N0 j + Real.log (S.card : ℝ) := by
  intro S T
  let f : (Fin L → ℕ) → ℝ := fun d ↦ Real.log (splitPolarSpectrum n L M hN j d : ℝ) -
    (polarSubcodeMinWeight n j : ℝ) * (Es / N0) -
    ∑ l : Fin L, Real.log (1 + (d l : ℝ) * (Es / N0) -
      blockSpecLogScaled L (splitPolarSpectrum n L M hN j d))
  have hterm : T = ∑ d ∈ S, Real.exp (-(L : ℝ) + f d) := by
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hmem := mem_minWeightBlockPatterns_iff.mp hd
    have hA : (0 : ℝ) < (splitPolarSpectrum n L M hN j d : ℝ) := Nat.cast_pos.mpr hmem.2.2
    have hsum_d : (∑ l : Fin L, (d l : ℝ)) = (polarSubcodeMinWeight n j : ℝ) := by
      exact_mod_cast hmem.2.1
    have hexp_num : ∏ l : Fin L, Real.exp (-((d l : ℝ) * (Es / N0) + 1)) =
        Real.exp (-(L : ℝ) - (polarSubcodeMinWeight n j : ℝ) * (Es / N0)) := by
      rw [← Real.exp_sum]; congr 1
      simp only [Finset.sum_neg_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, hsum_d,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]; ring
    have hexp_den : ∏ l : Fin L, (1 + (d l : ℝ) * (Es / N0) -
        blockSpecLogScaled L (splitPolarSpectrum n L M hN j d)) =
        Real.exp (∑ l : Fin L, Real.log (1 + (d l : ℝ) * (Es / N0) -
          blockSpecLogScaled L (splitPolarSpectrum n L M hN j d))) := by
      rw [Real.exp_sum]
      exact Finset.prod_congr rfl fun l _ ↦ (Real.exp_log (hpos d hd l)).symm
    rw [Finset.prod_div_distrib, hexp_num, hexp_den, mul_div_assoc', ← Real.exp_log hA,
      ← Real.exp_add, ← Real.exp_sub]
    congr 1; simp only [f]; ring
  rw [hterm]
  have hs := sup'_le_log_sum_exp_le S (minWeightBlockPatterns_nonempty n L M hN j)
    (fun d ↦ -(L : ℝ) + f d)
  have hsup : S.sup' (minWeightBlockPatterns_nonempty n L M hN j) (fun d ↦ -(L : ℝ) + f d) =
      -(L : ℝ) + blockLogUpperMetric n L M hN Es N0 j := by
    rw [blockLogUpperMetric_def]
    refine le_antisymm
      (Finset.sup'_le _ _ fun d hd ↦ add_le_add le_rfl (Finset.le_sup' f hd)) ?_
    obtain ⟨d, hd, hmax⟩ := S.exists_mem_eq_sup' (minWeightBlockPatterns_nonempty n L M hN j) f
    rw [hmax]
    exact Finset.le_sup' (fun d ↦ -(L : ℝ) + f d) hd
  simpa [hsup] using hs

/-- Relating `blockPdwScore` to `blockLogUpperMetric` via $\ln(1 + x) \le x$ (line 344):
when every denominator factor is positive, $2 \cdot \mathrm{PDW}_N^{(i)} \le
\mathrm{blockLogUpperMetric}$. -/
theorem two_mul_blockPdwScore_le_blockLogUpperMetric {n L M : ℕ} (hN : L * M = 2 ^ n)
    {Es N0 : ℝ} {j : Fin (2 ^ n)}
    (hpos : ∀ d ∈ minWeightBlockPatterns n L M hN j, ∀ l : Fin L,
      0 < 1 + (d l : ℝ) * (Es / N0) -
        blockSpecLogScaled L (splitPolarSpectrum n L M hN j d)) :
    2 * blockPdwScore n L M hN Es N0 j ≤ blockLogUpperMetric n L M hN Es N0 j := by
  have hL : 0 < L :=
    Nat.pos_of_ne_zero fun h ↦ (pow_ne_zero n two_ne_zero) (by simpa [h] using hN.symm)
  have hL0 : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hL.ne'
  obtain ⟨d, hd, hmax⟩ := (minWeightBlockPatterns n L M hN j).exists_mem_eq_sup'
    (minWeightBlockPatterns_nonempty n L M hN j) fun d ↦
      Real.log (splitPolarSpectrum n L M hN j d : ℝ) - (polarSubcodeMinWeight n j : ℝ) * (Es / N0)
  rw [blockPdwScore_def, hmax]
  have hsum_d : (∑ l : Fin L, (d l : ℝ)) = (polarSubcodeMinWeight n j : ℝ) := by
    exact_mod_cast (mem_minWeightBlockPatterns_iff.mp hd).2.1
  have hlog_le : ∑ l : Fin L, Real.log (1 + (d l : ℝ) * (Es / N0) -
        blockSpecLogScaled L (splitPolarSpectrum n L M hN j d)) ≤
      (polarSubcodeMinWeight n j : ℝ) * (Es / N0) -
        Real.log (splitPolarSpectrum n L M hN j d : ℝ) := by
    calc ∑ l : Fin L, Real.log (1 + (d l : ℝ) * (Es / N0) -
            blockSpecLogScaled L (splitPolarSpectrum n L M hN j d))
        ≤ ∑ l : Fin L, ((d l : ℝ) * (Es / N0) -
            blockSpecLogScaled L (splitPolarSpectrum n L M hN j d)) :=
          Finset.sum_le_sum fun l _ ↦ by linarith [Real.log_le_sub_one_of_pos (hpos d hd l)]
      _ = (polarSubcodeMinWeight n j : ℝ) * (Es / N0) -
            Real.log (splitPolarSpectrum n L M hN j d : ℝ) := by
          simp only [Finset.sum_sub_distrib, ← Finset.sum_mul, hsum_d, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, blockSpecLogScaled_apply]
          field_simp [hL0]
  have hle_term : 2 * (Real.log (splitPolarSpectrum n L M hN j d : ℝ) -
        (polarSubcodeMinWeight n j : ℝ) * (Es / N0)) ≤
      Real.log (splitPolarSpectrum n L M hN j d : ℝ) -
        (polarSubcodeMinWeight n j : ℝ) * (Es / N0) -
        ∑ l : Fin L, Real.log (1 + (d l : ℝ) * (Es / N0) -
          blockSpecLogScaled L (splitPolarSpectrum n L M hN j d)) := by linarith
  exact hle_term.trans (Finset.le_sup' (fun d ↦ Real.log (splitPolarSpectrum n L M hN j d : ℝ) -
    (polarSubcodeMinWeight n j : ℝ) * (Es / N0) - ∑ l : Fin L,
    Real.log (1 + (d l : ℝ) * (Es / N0) -
      blockSpecLogScaled L (splitPolarSpectrum n L M hN j d))) hd)

/-- **Example 1 ($L = 1$)** (Eq. (25), lines 359–362): for a single fading block,
$\mathrm{PDW}_N^{(i)} = \ln A_N^{(i)}(d_{\min}^{(i)}) - d_{\min}^{(i)} E_s/N_0$. -/
theorem blockPdwScore_one (n : ℕ) (Es N0 : ℝ) (j : Fin (2 ^ n)) :
    blockPdwScore n 1 (2 ^ n) (one_mul (2 ^ n)) Es N0 j =
      Real.log (polarSpectrum n j (polarSubcodeMinWeight n j) : ℝ) -
        (polarSubcodeMinWeight n j : ℝ) * (Es / N0) := by
  let d0 : Fin 1 → ℕ := fun _ ↦ polarSubcodeMinWeight n j
  have hmin_le : polarSubcodeMinWeight n j ≤ 2 ^ n := by
    obtain ⟨x, _, hxwt⟩ := exists_mem_polarCosetSubcode_hammingNorm_eq n j
    rw [← hxwt]; simpa using hammingNorm_le_card_fintype (x := x)
  have huniq : minWeightBlockPatterns n 1 (2 ^ n) (one_mul (2 ^ n)) j = {d0} := by
    obtain ⟨w, hw⟩ := minWeightBlockPatterns_nonempty n 1 (2 ^ n) (one_mul (2 ^ n)) j
    have hw_eq : w = d0 := by
      have hw' := (mem_minWeightBlockPatterns_iff.mp hw).2.1
      rw [Fin.sum_univ_one] at hw'; ext l; fin_cases l; exact hw'
    ext x; rw [Finset.mem_singleton]
    refine ⟨fun hx ↦ ?_, fun hx ↦ hx ▸ hw_eq ▸ hw⟩
    have hx' := (mem_minWeightBlockPatterns_iff.mp hx).2.1
    rw [Fin.sum_univ_one] at hx'; ext l; fin_cases l; exact hx'
  have hspec : splitPolarSpectrum n 1 (2 ^ n) (one_mul (2 ^ n)) j d0 =
      polarSpectrum n j (polarSubcodeMinWeight n j) := by
    have h := sum_splitPolarSpectrum_eq_polarSpectrum n 1 (2 ^ n) (one_mul (2 ^ n)) j
      (polarSubcodeMinWeight n j)
    have hfilt : (Fintype.piFinset fun _ : Fin 1 ↦ Finset.range (2 ^ n + 1)).filter
        (fun w ↦ ∑ l : Fin 1, w l = polarSubcodeMinWeight n j) = {d0} := by
      ext w
      simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range, Fin.sum_univ_one,
        Finset.mem_singleton]
      refine ⟨fun hw ↦ ?_, fun hw ↦ hw ▸ ⟨fun _ ↦ Nat.lt_succ_of_le hmin_le, rfl⟩⟩
      ext l; fin_cases l; exact hw.2
    rwa [hfilt, Finset.sum_singleton] at h
  rw [blockPdwScore_def,
    Finset.sup'_congr (minWeightBlockPatterns_nonempty n 1 (2 ^ n) (one_mul (2 ^ n)) j) huniq
      (fun _ _ ↦ rfl),
    Finset.sup'_singleton, hspec]

/-- Minimum-weight pairs `(d₁, d₂)` with `d₁ + d₂ = d_min` and `0 < A_N^{(i)}(d₁, d₂)` for
`L = 2` (Example 1, lines 364–367). -/
noncomputable def twoBlockMinWeightPairs (n : ℕ) (r : Fin (2 ^ (n + 1))) : Finset (ℕ × ℕ) :=
  (Finset.antidiagonal (polarSubcodeMinWeight (n + 1) r)).filter
    fun p ↦ 0 < polarSplitWeight n r p.1 p.2

/-- Definitional formula for `twoBlockMinWeightPairs`. -/
theorem twoBlockMinWeightPairs_def (n : ℕ) (r : Fin (2 ^ (n + 1))) :
    twoBlockMinWeightPairs n r =
      (Finset.antidiagonal (polarSubcodeMinWeight (n + 1) r)).filter
        fun p ↦ 0 < polarSplitWeight n r p.1 p.2 := by rfl

/-- `twoBlockMinWeightPairs n r` is nonempty. -/
theorem twoBlockMinWeightPairs_nonempty (n : ℕ) (r : Fin (2 ^ (n + 1))) :
    (twoBlockMinWeightPairs n r).Nonempty := by
  obtain ⟨d, hd⟩ := minWeightBlockPatterns_nonempty (n + 1) 2 (2 ^ n) (by ring) r
  have hd' := mem_minWeightBlockPatterns_iff.mp hd
  rw [Fin.sum_univ_two] at hd'
  refine ⟨(d 0, d 1), Finset.mem_filter.mpr ⟨Finset.mem_antidiagonal.mpr hd'.2.1, ?_⟩⟩
  rw [polarSplitWeight_def]
  have hvec : ![d 0, d 1] = d := by ext l; fin_cases l <;> rfl
  rw [← hvec] at hd'; exact hd'.2.2

/-- **Example 1 ($L = 2$)** (Eq. (26), lines 364–367):
$\mathrm{PDW}_N^{(i)} = \max_{d_1 + d_2 = d_{\min}^{(i)}}
[\ln A_N^{(i)}(d_1, d_2) - d_{\min}^{(i)} E_s/N_0]$. -/
theorem blockPdwScore_two (n : ℕ) (Es N0 : ℝ) (r : Fin (2 ^ (n + 1))) :
    blockPdwScore (n + 1) 2 (2 ^ n) (by ring) Es N0 r =
      (twoBlockMinWeightPairs n r).sup' (twoBlockMinWeightPairs_nonempty n r)
        fun p ↦ Real.log (polarSplitWeight n r p.1 p.2 : ℝ) -
          (polarSubcodeMinWeight (n + 1) r : ℝ) * (Es / N0) := by
  rw [blockPdwScore_def]
  refine le_antisymm (Finset.sup'_le _ _ fun d hd ↦ ?_) (Finset.sup'_le _ _ fun p hp ↦ ?_)
  · have hd' := mem_minWeightBlockPatterns_iff.mp hd
    rw [Fin.sum_univ_two] at hd'
    have hvec : ![d 0, d 1] = d := by ext l; fin_cases l <;> rfl
    have hp : (d 0, d 1) ∈ twoBlockMinWeightPairs n r :=
      Finset.mem_filter.mpr ⟨Finset.mem_antidiagonal.mpr hd'.2.1,
        by rw [polarSplitWeight_def, hvec]; exact hd'.2.2⟩
    have hle := Finset.le_sup' (fun p : ℕ × ℕ ↦
      Real.log (polarSplitWeight n r p.1 p.2 : ℝ) -
        (polarSubcodeMinWeight (n + 1) r : ℝ) * (Es / N0)) hp
    rw [polarSplitWeight_def, hvec] at hle; exact hle
  · rw [twoBlockMinWeightPairs_def, Finset.mem_filter, Finset.mem_antidiagonal] at hp
    have hp0 : p.1 ≤ 2 ^ n := by
      by_contra! hgt
      have h0 := splitPolarSpectrum_eq_zero_of_lt (n := n + 1) (L := 2) (M := 2 ^ n)
        (by ring) (j := r) (d := ![p.1, p.2]) (l := 0) hgt
      rw [← polarSplitWeight_def] at h0; omega
    have hp1 : p.2 ≤ 2 ^ n := by
      by_contra! hgt
      have h0 := splitPolarSpectrum_eq_zero_of_lt (n := n + 1) (L := 2) (M := 2 ^ n)
        (by ring) (j := r) (d := ![p.1, p.2]) (l := 1) hgt
      rw [← polarSplitWeight_def] at h0; omega
    have hd : ![p.1, p.2] ∈ minWeightBlockPatterns (n + 1) 2 (2 ^ n) (by ring) r :=
      mem_minWeightBlockPatterns_iff.mpr ⟨fun l ↦ by fin_cases l <;> assumption,
        by rw [Fin.sum_univ_two]; exact hp.1, by rw [← polarSplitWeight_def]; exact hp.2⟩
    have hle := Finset.le_sup' (fun d : Fin 2 → ℕ ↦
      Real.log (splitPolarSpectrum (n + 1) 2 (2 ^ n) (by ring) r d : ℝ) -
        (polarSubcodeMinWeight (n + 1) r : ℝ) * (Es / N0)) hd
    rw [← polarSplitWeight_def] at hle; exact hle

/-- **Example 1 upper-half collapse ($L = 2$, $2^n \le r.1$)** (combining Example 1 with
Lemma 3): for every upper-half channel, the PDW score collapses to the single equal-partition
term `d₁ = d₂ = d_min / 2`. -/
theorem blockPdwScore_two_upper {n : ℕ} {r : Fin (2 ^ (n + 1))} (hr : 2 ^ n ≤ r.1)
    (Es N0 : ℝ) :
    blockPdwScore (n + 1) 2 (2 ^ n) (by ring) Es N0 r =
      Real.log (polarSpectrum n
          ⟨r.1 - 2 ^ n, Nat.sub_lt_left_of_lt_add hr (by simpa [two_mul, pow_succ'] using r.2)⟩
          (polarSubcodeMinWeight (n + 1) r / 2) : ℝ) -
        (polarSubcodeMinWeight (n + 1) r : ℝ) * (Es / N0) := by
  rw [blockPdwScore_two]
  obtain ⟨p0, hp0⟩ := twoBlockMinWeightPairs_nonempty n r
  have hp_eq (p : ℕ × ℕ) (hp : p ∈ twoBlockMinWeightPairs n r) :
      p = (polarSubcodeMinWeight (n + 1) r / 2, polarSubcodeMinWeight (n + 1) r / 2) := by
    rw [twoBlockMinWeightPairs_def, Finset.mem_filter, Finset.mem_antidiagonal,
      polarSplitWeight_eq_ite_polarSpectrum hr] at hp
    have heq : p.1 = p.2 := by by_contra hne; simp [hne] at hp
    ext <;> omega
  have huniq : twoBlockMinWeightPairs n r =
      {(polarSubcodeMinWeight (n + 1) r / 2, polarSubcodeMinWeight (n + 1) r / 2)} := by
    ext p; rw [Finset.mem_singleton]
    exact ⟨fun hp ↦ hp_eq p hp, fun h ↦ h ▸ hp_eq p0 hp0 ▸ hp0⟩
  rw [Finset.sup'_congr (twoBlockMinWeightPairs_nonempty n r) huniq (fun _ _ ↦ rfl),
    Finset.sup'_singleton, polarSplitWeight_eq_ite_polarSpectrum hr]
  simp

/-- Concrete $N = 16, L = 2, M = 8$ minimum weight witness (`r = 8`, $i = 9$):
`polarSubcodeMinWeight 4 8 = 2`. -/
theorem polarSubcodeMinWeight_four_eight :
    polarSubcodeMinWeight 4 (8 : Fin (2 ^ 4)) = 2 := by
  have hex : ∃ c ∈ polarCosetSubcode 4 (8 : Fin (2 ^ 4)),
      blockWeightVec (by ring : 2 * 8 = 2 ^ 4) c = ![1, 1] := by
    have hspec : splitPolarSpectrum 4 2 8 (by ring) (8 : Fin (2 ^ 4)) ![1, 1] = 8 := by
      have h := table1_polarSplitWeight_upper.1
      rw [polarSplitWeight_def] at h
      exact h
    rw [splitPolarSpectrum_def, multiBlockWeightDistribution_eq_card_filter] at hspec
    have hne : 0 < #{ x ∈ (Set.toFinite (polarCosetSubcode 4 (8 : Fin (2 ^ 4)))).toFinset |
        blockWeightVec (by ring : 2 * 8 = 2 ^ 4) x = ![1, 1] } := by omega
    obtain ⟨c, hc⟩ := Finset.card_pos.mp hne
    rw [Finset.mem_filter, Set.Finite.mem_toFinset] at hc
    exact ⟨c, hc.1, hc.2⟩
  obtain ⟨c, hc, hwt⟩ := hex
  have hnorm : hammingNorm c = 2 := by
    rw [← sum_blockWeightVec (by ring : 2 * 8 = 2 ^ 4) c, hwt, Fin.sum_univ_two]
    rfl
  refine le_antisymm ((polarSubcodeMinWeight_le_of_mem hc).trans_eq hnorm) ?_
  obtain ⟨x, hx, hxwt⟩ := exists_mem_polarCosetSubcode_hammingNorm_eq 4 (8 : Fin (2 ^ 4))
  have hpos : ∀ l : Fin 2, 0 < blockWeightVec (by ring : 2 * 8 = 2 ^ 4) x l :=
    hasFullBlockDiversity_sixteen_eight x hx
  rw [← hxwt, ← sum_blockWeightVec (by ring : 2 * 8 = 2 ^ 4) x, Fin.sum_univ_two]
  have h0 := hpos 0
  have h1 := hpos 1
  omega

/-- Concrete joint positivity and Metric 1 inequality witness at $N = 16, L = 2, M = 8$
(`r = 8`, $i = 9$) and `Es = 1, N0 = 1`. -/
theorem two_mul_blockPdwScore_le_blockLogUpperMetric_sixteen_eight :
    let hN : 2 * 8 = 2 ^ 4 := rfl;
    (∀ d ∈ minWeightBlockPatterns 4 2 8 hN (8 : Fin (2 ^ 4)), ∀ l : Fin 2,
      0 < 1 + (d l : ℝ) * ((1 : ℝ) / 1) -
        blockSpecLogScaled 2 (splitPolarSpectrum 4 2 8 hN (8 : Fin (2 ^ 4)) d)) ∧
      2 * blockPdwScore 4 2 8 hN 1 1 (8 : Fin (2 ^ 4)) ≤
        blockLogUpperMetric 4 2 8 hN 1 1 (8 : Fin (2 ^ 4)) := by
  intro hN
  have hexp1_ge : (5 / 2 : ℝ) ≤ Real.exp 1 := by
    have hs := Real.sum_le_exp_of_nonneg (zero_le_one : (0 : ℝ) ≤ 1) 3
    norm_num [Finset.sum_range_succ, Nat.factorial] at hs
    exact hs
  have hlog8 : Real.log (8 : ℝ) < 4 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    calc (8 : ℝ) < (5 / 2 : ℝ) ^ 4 := by norm_num
      _ ≤ (Real.exp 1) ^ 4 := pow_le_pow_left₀ (by norm_num) hexp1_ge 4
      _ = Real.exp 4 := by rw [← Real.exp_nat_mul]; norm_num
  have hpos : ∀ d ∈ minWeightBlockPatterns 4 2 8 hN (8 : Fin (2 ^ 4)), ∀ l : Fin 2,
      0 < 1 + (d l : ℝ) * ((1 : ℝ) / 1) -
        blockSpecLogScaled 2 (splitPolarSpectrum 4 2 8 hN (8 : Fin (2 ^ 4)) d) := by
    intro d hd l
    have hmem := mem_minWeightBlockPatterns_iff.mp hd
    rw [polarSubcodeMinWeight_four_eight, Fin.sum_univ_two] at hmem
    have hdiv := (hasFullBlockDiversity_iff_splitPolarSpectrum hN (8 : Fin (2 ^ 4))).mp
      hasFullBlockDiversity_sixteen_eight d hmem.2.2.ne'
    have h0 := productDistance_pos_iff.mp hdiv 0
    have h1 := productDistance_pos_iff.mp hdiv 1
    have hsum2 : d 0 + d 1 = 2 := hmem.2.1
    have hd0 : d 0 = 1 := by omega
    have hd1 : d 1 = 1 := by omega
    have hd_eq : d = ![1, 1] := by
      ext k
      fin_cases k
      · exact hd0
      · exact hd1
    have hl_eq : d l = 1 := by
      fin_cases l
      · exact hd0
      · exact hd1
    rw [hl_eq, hd_eq]
    have hspec : splitPolarSpectrum 4 2 8 hN (8 : Fin (2 ^ 4)) ![1, 1] = 8 := by
      have h := table1_polarSplitWeight_upper.1
      rw [polarSplitWeight_def] at h
      exact h
    rw [hspec, blockSpecLogScaled_apply]
    norm_num
    linarith
  exact ⟨hpos, two_mul_blockPdwScore_le_blockLogUpperMetric hN hpos⟩

end Papers.arxiv_2003_13320
