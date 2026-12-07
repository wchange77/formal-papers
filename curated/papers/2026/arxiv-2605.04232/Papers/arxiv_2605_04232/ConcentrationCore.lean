module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yichen Tao, Hongfei Fu, Jiawei Chen,
   Jean-Baptiste Jeannin, "Probabilistic Floating-Point Round-Off Analysis via Concentration
   Inequalities", arXiv:2605.04232 (v1), https://arxiv.org/abs/2605.04232. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.ConditionalProbability

import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Mul
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.Probability.ConditionalProbability

/-!
# Concentration Inequality Foundations for Probabilistic Round-Off Analysis

This module formalizes the measure-theoretic and concentration-inequality foundations of
Yichen Tao, Hongfei Fu, Jiawei Chen, and Jean-Baptiste Jeannin,
"Probabilistic Floating-Point Round-Off Analysis via Concentration Inequalities"
(`arXiv:2605.04232v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2605_04232.markov_ineq`, `Papers.arxiv_2605_04232.markov_abs_pow_ineq`:
  Markov's inequality and its $n$-th absolute moment form.
* `Papers.arxiv_2605_04232.cmbFlagVal`, `Papers.arxiv_2605_04232.cmbFlag_prob_le`,
  `Papers.arxiv_2605_04232.cmbFlagVal_sub_const_eq`,
  `Papers.arxiv_2605_04232.antitoneOn_cmbFlagVal`,
  `Papers.arxiv_2605_04232.strictAntiOn_cmbFlagVal`:
  Central-moment-based (CMB) tail bound and monotonicity in the threshold $u$.
* `Papers.arxiv_2605_04232.binarySearchCmb`, `Papers.arxiv_2605_04232.binarySearchCmb_mem_Ioc`,
  `Papers.arxiv_2605_04232.binarySearchCmb_le`,
  `Papers.arxiv_2605_04232.mean_mul_lt_rpow_moment`:
  Bisection search over $(\ell, r)$ and strict separation $\ell < r$ via moment monotonicity.
* `Papers.arxiv_2605_04232.divFlagVal`, `Papers.arxiv_2605_04232.divFlag_prob_le`:
  Extension of the CMB probability bound to fractional expressions.
* `Papers.arxiv_2605_04232.subRegion`, `Papers.arxiv_2605_04232.cond_pi_subRegion`,
  `Papers.arxiv_2605_04232.localFlag`, `Papers.arxiv_2605_04232.partitionFlag`,
  `Papers.arxiv_2605_04232.partitionFlag_prob_le`,
  `Papers.arxiv_2605_04232.sum_weight_mul_integral_cond_eq`,
  `Papers.arxiv_2605_04232.cond_real_nonneg_eq_zero_of_lt`,
  `Papers.arxiv_2605_04232.cond_real_pos_eq_zero_of_le`:
  Range-partition refinement, conditional product factorization, law of total expectation over
  partition sub-regions, and zero-violation sub-region pruning.

## Source correspondence (`arXiv:2605.04232v1`)

* Section 2.3, Theorem 1 (`thm:markov`): `markov_ineq`, `markov_abs_pow_ineq`.
* Section 4.2.2, Theorem 4 (`thm:cmb-flag`): `cmbFlagVal`, `cmbFlag_prob_le`.
* Section 4.2.2, Algorithm 3 (`alg:cmb`): `binarySearchCmb`, `binarySearchCmb_mem_Ioc`,
  `binarySearchCmb_le`, `mean_mul_lt_rpow_moment`.
* Appendix C (`sec:flagmono`): `cmbFlagVal_sub_const_eq`, `antitoneOn_cmbFlagVal`,
  `strictAntiOn_cmbFlagVal`.
* Section 4.3, Theorem 6 (`thm:div-flag`): `divFlagVal`, `divFlag_prob_le`.
* Section 4.4, Algorithm 5 (`alg:partition`) and Theorem 8 (`thm:partitioncorrect`):
  `subRegion`, `cond_pi_subRegion`, `localFlag`, `partitionFlag`, `partitionFlag_prob_le`,
  `sum_weight_mul_integral_cond_eq`.
* Appendix E (`sec:fullexperiment`): `cond_real_nonneg_eq_zero_of_lt`,
  `cond_real_pos_eq_zero_of_le`.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped BigOperators ENNReal Function

namespace Papers.arxiv_2605_04232

/-! ### Markov's Inequality and Moment Bounds -/

/-- Markov's inequality for a non-negative integrable random variable `X` and `a > 0`. -/
theorem markov_ineq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ}
    (hX_nonneg : 0 ≤ᵐ[P] X) (hX_int : Integrable X P) {a : ℝ} (ha : 0 < a) :
    P.real {ω | a ≤ X ω} ≤ (∫ ω, X ω ∂P) / a := by
  rw [le_div_iff₀' ha]
  exact mul_meas_ge_le_integral_of_nonneg hX_nonneg hX_int a

/-- Higher-moment Markov inequality: for `1 ≤ n`, `a > 0`, and integrable `|X| ^ n`,
`P.real {ω | a ≤ |X ω|} ≤ (∫ ω, |X ω| ^ n ∂P) / a ^ n`. -/
theorem markov_abs_pow_ineq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ}
    {n : ℕ} (hn : 1 ≤ n) {a : ℝ} (ha : 0 < a)
    (hX_int : Integrable (fun ω ↦ |X ω| ^ n) P) :
    P.real {ω | a ≤ |X ω|} ≤ (∫ ω, |X ω| ^ n ∂P) / a ^ n := by
  have hn_ne : n ≠ 0 := by omega
  have hset : {ω | a ≤ |X ω|} = {ω | a ^ n ≤ |X ω| ^ n} := by
    ext ω
    exact (pow_le_pow_iff_left₀ ha.le (abs_nonneg (X ω)) hn_ne).symm
  rw [hset]
  exact markov_ineq (ae_of_all _ fun ω ↦ pow_nonneg (abs_nonneg (X ω)) n) hX_int (pow_pos ha n)

/-! ### Central-Moment-Based (CMB) Flag and Monotonicity -/

/-- The central-moment-based (CMB) probability flag `E[(K - E[K]) ^ n] / (E[K]) ^ n`. -/
@[expose] noncomputable def cmbFlagVal {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (K : Ω → ℝ) (n : ℕ) : ℝ :=
  (∫ ω, (K ω - ∫ ω', K ω' ∂P) ^ n ∂P) / (∫ ω, K ω ∂P) ^ n

/-- Definitional unfolding lemma for `cmbFlagVal`. -/
theorem cmbFlagVal_def {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (K : Ω → ℝ) (n : ℕ) :
    cmbFlagVal P K n = (∫ ω, (K ω - ∫ ω', K ω' ∂P) ^ n ∂P) / (∫ ω, K ω ∂P) ^ n :=
  rfl

/-- Shifting a random variable by a constant `u` shifts its mean by `-u` and leaves central
moments unchanged. -/
theorem cmbFlagVal_sub_const_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : Ω → ℝ} (hY : Integrable Y P) (u : ℝ) (n : ℕ) :
    cmbFlagVal P (fun ω ↦ Y ω - u) n =
      (∫ ω, (Y ω - ∫ ω', Y ω' ∂P) ^ n ∂P) / (∫ ω, Y ω ∂P - u) ^ n := by
  have hint : ∫ ω', (Y ω' - u) ∂P = ∫ ω', Y ω' ∂P - u := by
    rw [integral_sub hY (integrable_const u), integral_const, probReal_univ, smul_eq_mul, one_mul]
  rw [cmbFlagVal_def, hint]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
  ring_nf

/-- Central-moment-based tail bound: if `F ≤ᵐ[P] Y`, `n` is even, and `E[Y - u] < 0`, then
`P.real {ω | u ≤ F ω} ≤ cmbFlagVal P (fun ω ↦ Y ω - u) n`. -/
theorem cmbFlag_prob_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F Y : Ω → ℝ} {u : ℝ} {n : ℕ} (hn : Even n)
    (hFY : ∀ᵐ ω ∂P, F ω ≤ Y ω) (hY : Integrable Y P)
    (hKn : Integrable (fun ω ↦ (Y ω - u - ∫ ω', (Y ω' - u) ∂P) ^ n) P)
    (hμ : ∫ ω, (Y ω - u) ∂P < 0) :
    P.real {ω | u ≤ F ω} ≤ cmbFlagVal P (fun ω ↦ Y ω - u) n := by
  have hint : ∫ ω', (Y ω' - u) ∂P = ∫ ω', Y ω' ∂P - u := by
    rw [integral_sub hY (integrable_const u), integral_const, probReal_univ, smul_eq_mul, one_mul]
  rcases eq_or_ne n 0 with rfl | hn_ne
  · rw [cmbFlagVal_def]
    simp only [pow_zero, integral_const, probReal_univ, smul_eq_mul, mul_one, div_one]
    exact measureReal_le_one
  have hn_pos : 1 ≤ n := Nat.succ_le_of_lt (Nat.pos_of_ne_zero hn_ne)
  set μ : ℝ := ∫ ω', (Y ω' - u) ∂P
  have hμ_pos : 0 < -μ := neg_pos.mpr hμ
  have hle_ae : {ω | u ≤ F ω} ≤ᵐ[P] {ω | -μ ≤ |Y ω - u - μ|} := by
    filter_upwards [hFY] with ω hω huF
    have hK_nonneg : 0 ≤ Y ω - u := sub_nonneg.mpr (huF.trans hω)
    have h_ge : -μ ≤ Y ω - u - μ := by linarith
    exact h_ge.trans (le_abs_self _)
  have hprob_le : P.real {ω | u ≤ F ω} ≤ P.real {ω | -μ ≤ |Y ω - u - μ|} :=
    ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae hle_ae)
  have h_abs_int : Integrable (fun ω ↦ |Y ω - u - μ| ^ n) P := by
    simpa only [hn.pow_abs] using hKn
  have hmarkov := markov_abs_pow_ineq hn_pos hμ_pos h_abs_int
  have h_eq : (∫ ω, |Y ω - u - μ| ^ n ∂P) / (-μ) ^ n = cmbFlagVal P (fun ω ↦ Y ω - u) n := by
    rw [cmbFlagVal_def, hn.neg_pow]
    congr 1
    exact integral_congr_ae (ae_of_all _ fun ω ↦ hn.pow_abs _)
  exact hprob_le.trans (hmarkov.trans_eq h_eq)

/-- Monotonicity of the CMB flag in the threshold `u` for `u > E[Y]`. -/
theorem antitoneOn_cmbFlagVal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : Ω → ℝ} {n : ℕ} (hn : Even n) (hY : Integrable Y P) :
    AntitoneOn (fun u ↦ cmbFlagVal P (fun ω ↦ Y ω - u) n) (Set.Ioi (∫ ω, Y ω ∂P)) := by
  intro u hu v hv huv
  dsimp only
  have hnum_nonneg : 0 ≤ ∫ ω, (Y ω - ∫ ω', Y ω' ∂P) ^ n ∂P :=
    integral_nonneg fun ω ↦ hn.pow_nonneg _
  have hu_pos : 0 < u - ∫ ω, Y ω ∂P := sub_pos.mpr hu
  have huv_sub : u - ∫ ω, Y ω ∂P ≤ v - ∫ ω, Y ω ∂P := sub_le_sub_right huv _
  rw [cmbFlagVal_sub_const_eq hY u n, cmbFlagVal_sub_const_eq hY v n]
  have hden_u : (∫ ω, Y ω ∂P - u) ^ n = (u - ∫ ω, Y ω ∂P) ^ n := by
    rw [← neg_sub u (∫ ω, Y ω ∂P), hn.neg_pow]
  have hden_v : (∫ ω, Y ω ∂P - v) ^ n = (v - ∫ ω, Y ω ∂P) ^ n := by
    rw [← neg_sub v (∫ ω, Y ω ∂P), hn.neg_pow]
  rw [hden_u, hden_v]
  exact div_le_div_of_nonneg_left hnum_nonneg (pow_pos hu_pos n)
    (pow_le_pow_left₀ hu_pos.le huv_sub n)

/-- Strict antitone monotonicity of the CMB flag in `u` for `u > E[Y]` when `0 < n` and the
`n`-th central moment is strictly positive. -/
theorem strictAntiOn_cmbFlagVal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : Ω → ℝ} {n : ℕ} (hn : Even n) (hn_pos : 0 < n)
    (hY : Integrable Y P) (hnum_pos : 0 < ∫ ω, (Y ω - ∫ ω', Y ω' ∂P) ^ n ∂P) :
    StrictAntiOn (fun u ↦ cmbFlagVal P (fun ω ↦ Y ω - u) n) (Set.Ioi (∫ ω, Y ω ∂P)) := by
  intro u hu v hv huv
  dsimp only
  have hu_pos : 0 < u - ∫ ω, Y ω ∂P := sub_pos.mpr hu
  have huv_sub : u - ∫ ω, Y ω ∂P < v - ∫ ω, Y ω ∂P := sub_lt_sub_right huv _
  rw [cmbFlagVal_sub_const_eq hY u n, cmbFlagVal_sub_const_eq hY v n]
  have hden_u : (∫ ω, Y ω ∂P - u) ^ n = (u - ∫ ω, Y ω ∂P) ^ n := by
    rw [← neg_sub u (∫ ω, Y ω ∂P), hn.neg_pow]
  have hden_v : (∫ ω, Y ω ∂P - v) ^ n = (v - ∫ ω, Y ω ∂P) ^ n := by
    rw [← neg_sub v (∫ ω, Y ω ∂P), hn.neg_pow]
  rw [hden_u, hden_v]
  exact div_lt_div_of_pos_left hnum_pos (pow_pos hu_pos n)
    (pow_lt_pow_left₀ huv_sub hu_pos.le hn_pos.ne')

/-! ### Binary Search and Moment Separation -/

/-- Recursive bisection search on `(lo, hi]` seeking a small value `u` with `f u ≤ target`. -/
@[expose] noncomputable def binarySearchCmb (f : ℝ → ℝ) (target lo hi : ℝ) (steps : ℕ) : ℝ :=
  match steps with
  | 0 => hi
  | k + 1 =>
    let mid := (lo + hi) / 2
    if f mid ≤ target then binarySearchCmb f target lo mid k
    else binarySearchCmb f target mid hi k

/-- Unfolding lemma for zero steps of `binarySearchCmb`. -/
@[simp, grind =]
theorem binarySearchCmb_zero (f : ℝ → ℝ) (target lo hi : ℝ) :
    binarySearchCmb f target lo hi 0 = hi :=
  rfl

/-- Unfolding lemma for a recursive step of `binarySearchCmb`. -/
@[simp, grind =]
theorem binarySearchCmb_succ (f : ℝ → ℝ) (target lo hi : ℝ) (k : ℕ) :
    binarySearchCmb f target lo hi (k + 1) =
      let mid := (lo + hi) / 2
      if f mid ≤ target then binarySearchCmb f target lo mid k
      else binarySearchCmb f target mid hi k :=
  rfl

/-- If `lo < hi`, the output of `binarySearchCmb` remains strictly above `lo` and at most `hi`. -/
theorem binarySearchCmb_mem_Ioc (f : ℝ → ℝ) (target lo hi : ℝ) (steps : ℕ) (h : lo < hi) :
    lo < binarySearchCmb f target lo hi steps ∧ binarySearchCmb f target lo hi steps ≤ hi := by
  induction steps generalizing lo hi with
  | zero => exact ⟨h, le_rfl⟩
  | succ k ih =>
    rw [binarySearchCmb_succ]
    dsimp only
    have hlo_mid : lo < (lo + hi) / 2 := by linarith
    have hmid_hi : (lo + hi) / 2 < hi := by linarith
    split_ifs with hcond
    · obtain ⟨h1, h2⟩ := ih lo ((lo + hi) / 2) hlo_mid
      exact ⟨h1, h2.trans hmid_hi.le⟩
    · obtain ⟨h1, h2⟩ := ih ((lo + hi) / 2) hi hmid_hi
      exact ⟨hlo_mid.trans h1, h2⟩

/-- If `f hi ≤ target`, then `f (binarySearchCmb f target lo hi steps) ≤ target`. -/
theorem binarySearchCmb_le (f : ℝ → ℝ) (target lo hi : ℝ) (steps : ℕ) (hhi : f hi ≤ target) :
    f (binarySearchCmb f target lo hi steps) ≤ target := by
  induction steps generalizing lo hi with
  | zero => exact hhi
  | succ k ih =>
    rw [binarySearchCmb_succ]
    dsimp only
    split_ifs with hcond
    · exact ih lo ((lo + hi) / 2) hcond
    · exact ih ((lo + hi) / 2) hi hhi

/-- On a probability space, a non-negative random variable with finite `n`-th moment (`1 ≤ n`)
is integrable and satisfies `(∫ ω, Y ω ∂P) ^ n ≤ ∫ ω, Y ω ^ n ∂P`. -/
private theorem integrable_and_integral_pow_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : Ω → ℝ} (hY_nonneg : 0 ≤ᵐ[P] Y) {n : ℕ} (hn : 1 ≤ n)
    (hYn_int : Integrable (fun ω ↦ Y ω ^ n) P) :
    Integrable Y P ∧ (∫ ω, Y ω ∂P) ^ n ≤ ∫ ω, Y ω ^ n ∂P := by
  have hn_ne : n ≠ 0 := Nat.one_le_iff_ne_zero.mp hn
  have hY_ae : Y =ᵐ[P] fun ω ↦ (Y ω ^ n) ^ (1 / (n : ℝ)) := by
    filter_upwards [hY_nonneg] with ω hω
    rw [one_div]
    exact (Real.pow_rpow_inv_natCast hω hn_ne).symm
  have hY_meas : AEStronglyMeasurable Y P := by
    refine AEStronglyMeasurable.congr ?_ hY_ae.symm
    exact (hYn_int.aemeasurable.pow_const (1 / (n : ℝ))).aestronglyMeasurable
  have hY_int : Integrable Y P := by
    refine Integrable.mono' (Integrable.add hYn_int (integrable_const 1)) hY_meas ?_
    filter_upwards [hY_nonneg] with ω hω
    dsimp only [Pi.add_apply]
    rw [Real.norm_of_nonneg hω]
    rcases le_or_gt (Y ω) 1 with h1 | h1
    · linarith [pow_nonneg hω n]
    · have hp : Y ω ≤ Y ω ^ n := by
        simpa using pow_le_pow_right₀ h1.le hn
      linarith
  have hjensen : (∫ ω, Y ω ∂P) ^ n ≤ ∫ ω, Y ω ^ n ∂P :=
    (convexOn_pow n).map_integral_le (continuousOn_pow n) isClosed_Ici hY_nonneg hY_int hYn_int
  exact ⟨hY_int, hjensen⟩

/-- Strict separation `ε * E[Y] < ε * (E[Y ^ n] / (1 - c)) ^ (1 / n)` between the lower and
upper endpoints of the CMB binary search interval. -/
theorem mean_mul_lt_rpow_moment {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : Ω → ℝ} (hY_nonneg : 0 ≤ᵐ[P] Y)
    {ε c : ℝ} (hε : 0 < ε) (hc : c ∈ Set.Ioo 0 1) {n : ℕ} (hn : 2 ≤ n)
    (hYn_int : Integrable (fun ω ↦ Y ω ^ n) P) (hYn_pos : 0 < ∫ ω, Y ω ^ n ∂P) :
    ε * (∫ ω, Y ω ∂P) < ε * ((∫ ω, Y ω ^ n ∂P) / (1 - c)) ^ (1 / (n : ℝ)) := by
  have hn1 : 1 ≤ n := by omega
  have hn_ne : n ≠ 0 := by omega
  have hpow_le : (∫ ω, Y ω ∂P) ^ n ≤ ∫ ω, Y ω ^ n ∂P :=
    (integrable_and_integral_pow_le hY_nonneg hn1 hYn_int).2
  have hmean_nonneg : 0 ≤ ∫ ω, Y ω ∂P := integral_nonneg_of_ae hY_nonneg
  have hmean_le_rpow : ∫ ω, Y ω ∂P ≤ (∫ ω, Y ω ^ n ∂P) ^ (1 / (n : ℝ)) := by
    calc ∫ ω, Y ω ∂P = ((∫ ω, Y ω ∂P) ^ n) ^ (1 / (n : ℝ)) := by
          rw [one_div]
          exact (Real.pow_rpow_inv_natCast hmean_nonneg hn_ne).symm
      _ ≤ (∫ ω, Y ω ^ n ∂P) ^ (1 / (n : ℝ)) :=
          Real.rpow_le_rpow (pow_nonneg hmean_nonneg n) hpow_le (by positivity)
  have h1mc_pos : 0 < 1 - c := sub_pos.mpr hc.2
  have h1mc_lt : 1 - c < 1 := sub_lt_self 1 hc.1
  have hmom_lt : ∫ ω, Y ω ^ n ∂P < (∫ ω, Y ω ^ n ∂P) / (1 - c) := by
    rw [lt_div_iff₀ h1mc_pos]
    exact mul_lt_of_lt_one_right hYn_pos h1mc_lt
  have hrpow_lt : (∫ ω, Y ω ^ n ∂P) ^ (1 / (n : ℝ)) <
      ((∫ ω, Y ω ^ n ∂P) / (1 - c)) ^ (1 / (n : ℝ)) :=
    Real.rpow_lt_rpow hYn_pos.le hmom_lt (by positivity)
  exact mul_lt_mul_of_pos_left (hmean_le_rpow.trans_lt hrpow_lt) hε

/-! ### Fractional Expression Flag -/

/-- The CMB probability flag for fractional expressions, evaluated on
`pVal ω * ε - (qVal ω) ^ 2 * u`. -/
@[expose] noncomputable def divFlagVal {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (pVal qVal : Ω → ℝ) (ε u : ℝ) (n : ℕ) : ℝ :=
  cmbFlagVal P (fun ω ↦ pVal ω * ε - (qVal ω) ^ 2 * u) n

/-- Definitional unfolding lemma for `divFlagVal`. -/
theorem divFlagVal_def {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (pVal qVal : Ω → ℝ) (ε u : ℝ) (n : ℕ) :
    divFlagVal P pVal qVal ε u n =
      cmbFlagVal P (fun ω ↦ pVal ω * ε - (qVal ω) ^ 2 * u) n :=
  rfl

/-- CMB upper bound for fractional expressions: if `qVal ≠ 0` and `F * qVal ^ 2 ≤ pVal * ε`
almost everywhere, and `E[pVal * ε - qVal ^ 2 * u] < 0`, then `P.real {ω | u ≤ F ω}` is bounded
by `divFlagVal P pVal qVal ε u n`. -/
theorem divFlag_prob_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F pVal qVal : Ω → ℝ} {ε u : ℝ} {n : ℕ} (hn : Even n)
    (hq_ne : ∀ᵐ ω ∂P, qVal ω ≠ 0)
    (hF : ∀ᵐ ω ∂P, F ω * (qVal ω) ^ 2 ≤ pVal ω * ε)
    (hKu_int : Integrable (fun ω ↦ pVal ω * ε - (qVal ω) ^ 2 * u) P)
    (hKun_int : Integrable (fun ω ↦
      (pVal ω * ε - (qVal ω) ^ 2 * u -
        ∫ ω', (pVal ω' * ε - (qVal ω') ^ 2 * u) ∂P) ^ n) P)
    (hμ : ∫ ω, (pVal ω * ε - (qVal ω) ^ 2 * u) ∂P < 0) :
    P.real {ω | u ≤ F ω} ≤ divFlagVal P pVal qVal ε u n := by
  have hset_le : {ω | u ≤ F ω} ≤ᵐ[P] {ω | 0 ≤ (F ω - u) * (qVal ω) ^ 2} := by
    filter_upwards [hq_ne] with ω _ huF
    exact mul_nonneg (sub_nonneg.mpr huF) (sq_nonneg (qVal ω))
  have hprob_le : P.real {ω | u ≤ F ω} ≤ P.real {ω | 0 ≤ (F ω - u) * (qVal ω) ^ 2} :=
    ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae hset_le)
  have hFY : ∀ᵐ ω ∂P, (F ω - u) * (qVal ω) ^ 2 ≤ pVal ω * ε - (qVal ω) ^ 2 * u := by
    filter_upwards [hF] with ω hω
    linarith
  have hcmb := cmbFlag_prob_le (u := (0 : ℝ)) hn hFY hKu_int
    (by simpa only [sub_zero] using hKun_int) (by simpa only [sub_zero] using hμ)
  have hflag : cmbFlagVal P (fun ω ↦ (pVal ω * ε - (qVal ω) ^ 2 * u) - 0) n =
      divFlagVal P pVal qVal ε u n := by
    simp only [sub_zero, divFlagVal_def]
  exact hprob_le.trans (hcmb.trans_eq hflag)

/-- Variant of `divFlag_prob_le` taking the quotient bound `F ≤ᵐ[P] pVal * ε / qVal ^ 2`. -/
theorem divFlag_prob_le_of_div {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F pVal qVal : Ω → ℝ} {ε u : ℝ} {n : ℕ} (hn : Even n)
    (hq_ne : ∀ᵐ ω ∂P, qVal ω ≠ 0)
    (hF : ∀ᵐ ω ∂P, F ω ≤ (pVal ω * ε) / (qVal ω) ^ 2)
    (hKu_int : Integrable (fun ω ↦ pVal ω * ε - (qVal ω) ^ 2 * u) P)
    (hKun_int : Integrable (fun ω ↦
      (pVal ω * ε - (qVal ω) ^ 2 * u -
        ∫ ω', (pVal ω' * ε - (qVal ω') ^ 2 * u) ∂P) ^ n) P)
    (hμ : ∫ ω, (pVal ω * ε - (qVal ω) ^ 2 * u) ∂P < 0) :
    P.real {ω | u ≤ F ω} ≤ divFlagVal P pVal qVal ε u n := by
  have hF_mul : ∀ᵐ ω ∂P, F ω * (qVal ω) ^ 2 ≤ pVal ω * ε := by
    filter_upwards [hq_ne, hF] with ω hq hω
    exact (le_div_iff₀ (sq_pos_of_ne_zero hq)).mp hω
  exact divFlag_prob_le hn hq_ne hF_mul hKu_int hKun_int hμ

/-! ### Range Partition Refinement -/

/-- Cartesian product sub-region indexed by `idx : Fin m → Fin b`. -/
@[expose] def subRegion {m b : ℕ} (subRange : Fin m → Fin b → Set ℝ)
    (idx : Fin m → Fin b) : Set (Fin m → ℝ) :=
  Set.pi Set.univ fun j ↦ subRange j (idx j)

/-- Membership characterization for `subRegion`. -/
@[simp, grind =]
theorem mem_subRegion {m b : ℕ} (subRange : Fin m → Fin b → Set ℝ)
    (idx : Fin m → Fin b) (x : Fin m → ℝ) :
    x ∈ subRegion subRange idx ↔ ∀ j, x j ∈ subRange j (idx j) := by
  simp [subRegion]

/-- Sub-regions corresponding to distinct multi-indices are disjoint when the per-coordinate
sub-ranges are pairwise disjoint. -/
theorem subRegion_pairwiseDisjoint {m b : ℕ} {subRange : Fin m → Fin b → Set ℝ}
    (hDisj : ∀ j, Pairwise (Disjoint on subRange j)) :
    Pairwise (Disjoint on subRegion subRange) := by
  intro idx₁ idx₂ hne
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hne
  change Disjoint (subRegion subRange idx₁) (subRegion subRange idx₂)
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  exact Set.disjoint_left.mp (hDisj j hj)
    ((mem_subRegion subRange idx₁ x).mp hx₁ j) ((mem_subRegion subRange idx₂ x).mp hx₂ j)

/-- Each `subRegion` is measurable when all coordinate sub-ranges are measurable. -/
theorem measurableSet_subRegion {m b : ℕ} {subRange : Fin m → Fin b → Set ℝ}
    (hMeas : ∀ j k, MeasurableSet (subRange j k)) (idx : Fin m → Fin b) :
    MeasurableSet (subRegion subRange idx) :=
  MeasurableSet.univ_pi fun j ↦ hMeas j (idx j)

/-- The union of all `subRegion`s equals the product of the per-coordinate unions. -/
theorem iUnion_subRegion_eq {m b : ℕ} (subRange : Fin m → Fin b → Set ℝ) :
    (⋃ idx : Fin m → Fin b, subRegion subRange idx) =
      Set.pi Set.univ fun j ↦ ⋃ k : Fin b, subRange j k :=
  Set.iUnion_univ_pi subRange

/-- Real product measure of a `subRegion` equals the product of coordinate probabilities. -/
theorem measureReal_subRegion {m b : ℕ} (D : Fin m → Measure ℝ)
    [∀ j, SigmaFinite (D j)] (subRange : Fin m → Fin b → Set ℝ) (idx : Fin m → Fin b) :
    (Measure.pi D).real (subRegion subRange idx) =
      ∏ j : Fin m, (D j).real (subRange j (idx j)) := by
  simp only [measureReal_def, subRegion, Measure.pi_pi, ENNReal.toReal_prod]

/-- Conditioning a product measure `Measure.pi D` on a `subRegion` factors as the product of the
coordinate conditional measures. -/
theorem cond_pi_subRegion {m b : ℕ} (D : Fin m → Measure ℝ)
    [∀ j, IsFiniteMeasure (D j)] (subRange : Fin m → Fin b → Set ℝ)
    (idx : Fin m → Fin b) :
    ProbabilityTheory.cond (Measure.pi D) (subRegion subRange idx) =
      Measure.pi fun j ↦ ProbabilityTheory.cond (D j) (subRange j (idx j)) := by
  have _ : ∀ j, SigmaFinite (ProbabilityTheory.cond (D j) (subRange j (idx j))) :=
    fun j ↦ inferInstance
  refine (Measure.pi_eq fun s hs ↦ ?_).symm
  rw [ProbabilityTheory.cond, smul_apply, smul_eq_mul, subRegion, Measure.restrict_pi_pi,
    Measure.pi_pi, Measure.pi_pi,
    ENNReal.prod_inv_distrib fun j _ k _ _ ↦ Or.inr (measure_ne_top (D k) _),
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [ProbabilityTheory.cond, smul_apply, smul_eq_mul]

/-- Local CMB flag on a conditioned sub-region, capped at `1` and defaulting to `1`
when `E[K] ≥ 0`. -/
@[expose] noncomputable def localFlag {α : Type*} [MeasurableSpace α]
    (Q : Measure α) (K : α → ℝ) (n : ℕ) : ℝ :=
  let μ := ∫ ω, K ω ∂Q
  if μ < 0 then min 1 ((∫ ω, (K ω - μ) ^ n ∂Q) / μ ^ n) else 1

/-- Definitional unfolding lemma for `localFlag`. -/
theorem localFlag_def {α : Type*} [MeasurableSpace α]
    (Q : Measure α) (K : α → ℝ) (n : ℕ) :
    localFlag Q K n =
      let μ := ∫ ω, K ω ∂Q
      if μ < 0 then min 1 ((∫ ω, (K ω - μ) ^ n ∂Q) / μ ^ n) else 1 :=
  rfl

/-- `localFlag` expressed in terms of `cmbFlagVal`. -/
theorem localFlag_eq_min_cmbFlagVal {α : Type*} [MeasurableSpace α]
    (Q : Measure α) (K : α → ℝ) (n : ℕ) :
    localFlag Q K n = if ∫ ω, K ω ∂Q < 0 then min 1 (cmbFlagVal Q K n) else 1 :=
  rfl

/-- Partition-refined CMB flag aggregating weighted local flags across all sub-regions. -/
@[expose] noncomputable def partitionFlag {m b : ℕ} (D : Fin m → Measure ℝ)
    (subRange : Fin m → Fin b → Set ℝ) (K : (Fin m → ℝ) → ℝ) (n : ℕ) : ℝ :=
  ∑ idx : Fin m → Fin b,
    (∏ j : Fin m, (D j).real (subRange j (idx j))) *
      localFlag (ProbabilityTheory.cond (Measure.pi D) (subRegion subRange idx)) K n

/-- Definitional unfolding lemma for `partitionFlag`. -/
theorem partitionFlag_def {m b : ℕ} (D : Fin m → Measure ℝ)
    (subRange : Fin m → Fin b → Set ℝ) (K : (Fin m → ℝ) → ℝ) (n : ℕ) :
    partitionFlag D subRange K n =
      ∑ idx : Fin m → Fin b,
        (∏ j : Fin m, (D j).real (subRange j (idx j))) *
          localFlag (ProbabilityTheory.cond (Measure.pi D) (subRegion subRange idx)) K n :=
  rfl

/-- Every coordinate-partition family covers `Measure.pi D` with probability `1`. -/
private theorem measure_iUnion_subRegion_eq_one {m b : ℕ} (D : Fin m → Measure ℝ)
    [∀ j, IsProbabilityMeasure (D j)] {subRange : Fin m → Fin b → Set ℝ}
    (hCover : ∀ j, (D j) (⋃ k, subRange j k) = 1) :
    (Measure.pi D) (⋃ idx : Fin m → Fin b, subRegion subRange idx) = 1 := by
  rw [iUnion_subRegion_eq, Measure.pi_pi]
  exact Finset.prod_eq_one fun j _ ↦ hCover j

/-- On a positive-measure sub-region, `K` and `(K - E_Q[K]) ^ n` are integrable under
`Q = cond (Measure.pi D) B` when `|K| ^ n` is `Measure.pi D`-integrable and `n ≠ 0`. -/
private theorem cond_integrable_of_integrable_abs_pow {α : Type*} [MeasurableSpace α]
    {P : Measure α} [IsFiniteMeasure P] {B : Set α} (hB_pos : P B ≠ 0) {K : α → ℝ}
    (hK_meas : Measurable K) {n : ℕ} (hn_ne : n ≠ 0)
    (hKn : Integrable (fun x ↦ |K x| ^ n) P) :
    Integrable K (ProbabilityTheory.cond P B) ∧
      Integrable (fun x ↦ |K x - ∫ y, K y ∂ProbabilityTheory.cond P B| ^ n)
        (ProbabilityTheory.cond P B) := by
  have _ : IsProbabilityMeasure (ProbabilityTheory.cond P B) :=
    ProbabilityTheory.cond_isProbabilityMeasure hB_pos
  have hc_ne_top : (P B)⁻¹ ≠ ∞ := ENNReal.inv_ne_top.mpr hB_pos
  have hKn_cond : Integrable (fun x ↦ |K x| ^ n) (ProbabilityTheory.cond P B) := by
    rw [ProbabilityTheory.cond]
    exact hKn.restrict.smul_measure hc_ne_top
  have hK_memLp : MemLp K n (ProbabilityTheory.cond P B) := by
    have hrpow :
        Integrable (fun x ↦ ‖K x‖ ^ ((n : ℝ≥0∞).toReal)) (ProbabilityTheory.cond P B) := by
      simpa only [Real.norm_eq_abs, ENNReal.toReal_natCast, Real.rpow_natCast] using hKn_cond
    exact (integrable_norm_rpow_iff hK_meas.aestronglyMeasurable
      (Nat.cast_ne_zero.mpr hn_ne) (ENNReal.natCast_ne_top n)).mp hrpow
  have hK_int : Integrable K (ProbabilityTheory.cond P B) :=
    memLp_one_iff_integrable.mp
      (hK_memLp.mono_exponent (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn_ne))
  have hK_sub_memLp : MemLp (fun x ↦ K x - ∫ y, K y ∂ProbabilityTheory.cond P B) n
      (ProbabilityTheory.cond P B) :=
    hK_memLp.sub (memLp_const _)
  have hK_sub_int : Integrable (fun x ↦ |K x - ∫ y, K y ∂ProbabilityTheory.cond P B| ^ n)
      (ProbabilityTheory.cond P B) := by
    simpa only [Real.norm_eq_abs] using hK_sub_memLp.integrable_norm_pow hn_ne
  exact ⟨hK_int, hK_sub_int⟩

/-- Soundness of range-partition refinement: `(Measure.pi D).real {x | 0 ≤ K x}` is bounded above
by `partitionFlag D subRange K n`. -/
theorem partitionFlag_prob_le {m b : ℕ} (D : Fin m → Measure ℝ)
    [∀ j, IsProbabilityMeasure (D j)] (subRange : Fin m → Fin b → Set ℝ)
    (hMeas : ∀ j k, MeasurableSet (subRange j k))
    (hDisj : ∀ j, Pairwise (Disjoint on subRange j))
    (hCover : ∀ j, (D j) (⋃ k, subRange j k) = 1)
    (K : (Fin m → ℝ) → ℝ) (hK_meas : Measurable K) {n : ℕ} (hn : Even n)
    (hKn : Integrable (fun x ↦ |K x| ^ n) (Measure.pi D)) :
    (Measure.pi D).real {x | 0 ≤ K x} ≤ partitionFlag D subRange K n := by
  set P := Measure.pi D
  set E : Set (Fin m → ℝ) := {x | 0 ≤ K x}
  have hE_meas : MeasurableSet E := hK_meas measurableSet_Ici
  have hB_meas : ∀ idx, MeasurableSet (subRegion subRange idx) :=
    measurableSet_subRegion hMeas
  have hU_prob : P (⋃ idx : Fin m → Fin b, subRegion subRange idx) = 1 :=
    measure_iUnion_subRegion_eq_one D hCover
  have hU_compl : P (⋃ idx : Fin m → Fin b, subRegion subRange idx)ᶜ = 0 := by
    rw [measure_compl (MeasurableSet.iUnion hB_meas) (measure_ne_top P _), hU_prob, measure_univ,
      tsub_self]
  have hPE_eq : P E = P (E ∩ ⋃ idx : Fin m → Fin b, subRegion subRange idx) :=
    (measure_inter_conull (s := E) hU_compl).symm
  have h_inter_iUnion :
      E ∩ (⋃ idx : Fin m → Fin b, subRegion subRange idx) =
        ⋃ idx ∈ (Finset.univ : Finset (Fin m → Fin b)), (subRegion subRange idx ∩ E) := by
    ext x
    simp [and_comm]
  have h_disj_inter :
      Set.Pairwise (Finset.univ : Finset (Fin m → Fin b))
        (Disjoint on fun idx ↦ subRegion subRange idx ∩ E) := by
    intro idx₁ _ idx₂ _ hne
    exact (subRegion_pairwiseDisjoint hDisj hne).mono Set.inter_subset_left Set.inter_subset_left
  have hPE_sum : P.real E = ∑ idx : Fin m → Fin b, P.real (subRegion subRange idx ∩ E) := by
    rw [measureReal_def, hPE_eq, h_inter_iUnion, measure_biUnion_finset h_disj_inter
      (fun idx _ ↦ (hB_meas idx).inter hE_meas),
      ENNReal.toReal_sum (fun idx _ ↦ measure_ne_top P _)]
    rfl
  rw [hPE_sum, partitionFlag_def]
  refine Finset.sum_le_sum fun idx _ ↦ ?_
  have h_weight : P.real (subRegion subRange idx) =
      ∏ j : Fin m, (D j).real (subRange j (idx j)) :=
    measureReal_subRegion D subRange idx
  rw [← h_weight]
  by_cases hB_zero : P (subRegion subRange idx) = 0
  · have h_inter_zero : P (subRegion subRange idx ∩ E) = 0 :=
      measure_mono_null Set.inter_subset_left hB_zero
    simp [measureReal_def, hB_zero, h_inter_zero]
  have _ : IsProbabilityMeasure (ProbabilityTheory.cond P (subRegion subRange idx)) :=
    ProbabilityTheory.cond_isProbabilityMeasure hB_zero
  have h_mul_eq : P.real (subRegion subRange idx ∩ E) =
      P.real (subRegion subRange idx) *
        (ProbabilityTheory.cond P (subRegion subRange idx)).real E := by
    have hmul := ProbabilityTheory.cond_mul_eq_inter (hB_meas idx) E P
    have hreal := congrArg ENNReal.toReal hmul
    rw [ENNReal.toReal_mul] at hreal
    simpa only [measureReal_def, mul_comm] using hreal.symm
  rw [h_mul_eq]
  refine mul_le_mul_of_nonneg_left ?_ measureReal_nonneg
  set Q := ProbabilityTheory.cond P (subRegion subRange idx)
  rw [localFlag_def]
  dsimp only
  split_ifs with hμ
  · refine le_min measureReal_le_one ?_
    rcases eq_or_ne n 0 with rfl | hn_ne
    · simp only [pow_zero, integral_const, probReal_univ, smul_eq_mul, mul_one, div_one]
      exact measureReal_le_one
    have ⟨hK_int, hK_sub_abs_int⟩ :=
      cond_integrable_of_integrable_abs_pow hB_zero hK_meas hn_ne hKn
    have hK_sub_int : Integrable (fun x ↦ (K x - ∫ y, K y ∂Q) ^ n) Q := by
      simpa only [hn.pow_abs] using hK_sub_abs_int
    have hcmb := cmbFlag_prob_le (P := Q) (F := K) (Y := K) (u := 0) hn
      (ae_of_all _ fun _ ↦ le_rfl) hK_int (by simpa only [sub_zero] using hK_sub_int)
      (by simpa only [sub_zero] using hμ)
    simpa only [sub_zero, cmbFlagVal_def] using hcmb
  · exact measureReal_le_one

/-- Law of total expectation over partitioned sub-regions: the weighted sum of conditional
expectations equals the global expectation under `Measure.pi D`. -/
theorem sum_weight_mul_integral_cond_eq {m b : ℕ} (D : Fin m → Measure ℝ)
    [∀ j, IsProbabilityMeasure (D j)] (subRange : Fin m → Fin b → Set ℝ)
    (hMeas : ∀ j k, MeasurableSet (subRange j k))
    (hDisj : ∀ j, Pairwise (Disjoint on subRange j))
    (hCover : ∀ j, (D j) (⋃ k, subRange j k) = 1)
    (g : (Fin m → ℝ) → ℝ) (hg : Integrable g (Measure.pi D)) :
    ∑ idx : Fin m → Fin b, (∏ j : Fin m, (D j).real (subRange j (idx j))) *
      (∫ x, g x ∂ProbabilityTheory.cond (Measure.pi D) (subRegion subRange idx)) =
      ∫ x, g x ∂Measure.pi D := by
  have hB_meas : ∀ idx, MeasurableSet (subRegion subRange idx) :=
    measurableSet_subRegion hMeas
  have hterm : ∀ idx : Fin m → Fin b,
      (∏ j : Fin m, (D j).real (subRange j (idx j))) *
        (∫ x, g x ∂ProbabilityTheory.cond (Measure.pi D) (subRegion subRange idx)) =
        ∫ x in subRegion subRange idx, g x ∂Measure.pi D := by
    intro idx
    rw [← measureReal_subRegion D subRange idx, measureReal_def,
      ← ENNReal.coe_toNNReal_eq_toReal, ← smul_eq_mul, ← NNReal.smul_def,
      Measure.toNNReal_smul_integral_cond_eq_setIntegral (Measure.pi D)
        (subRegion subRange idx) g (measure_ne_top (Measure.pi D) _)]
  simp_rw [hterm]
  rw [← integral_iUnion_fintype hB_meas (subRegion_pairwiseDisjoint hDisj)
    (fun _ ↦ hg.integrableOn)]
  refine (integral_eq_setIntegral ?_ g).symm
  rw [ae_iff]
  have hcompl : {a | a ∉ ⋃ idx : Fin m → Fin b, subRegion subRange idx} =
      (⋃ idx : Fin m → Fin b, subRegion subRange idx)ᶜ := rfl
  rw [hcompl, prob_compl_eq_zero_iff (MeasurableSet.iUnion hB_meas)]
  exact measure_iUnion_subRegion_eq_one D hCover

/-- Zero-flag lemma for strictly negative sub-regions: if `K x < 0` on `B`, then the conditional
probability of `{x | 0 ≤ K x}` given `B` is `0`. -/
theorem cond_real_nonneg_eq_zero_of_lt {α : Type*} [MeasurableSpace α]
    (P : Measure α) {B : Set α} (hB : MeasurableSet B) {K : α → ℝ}
    (hK : ∀ x ∈ B, K x < 0) :
    (ProbabilityTheory.cond P B).real {x | 0 ≤ K x} = 0 := by
  have h_empty : B ∩ {x | 0 ≤ K x} = ∅ := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro hxB
    exact not_le_of_gt (hK x hxB)
  simp [measureReal_def, ProbabilityTheory.cond_apply hB, h_empty]

/-- Zero-flag lemma for non-positive sub-regions: if `K x ≤ 0` on `B`, then the conditional
probability of `{x | 0 < K x}` given `B` is `0`. -/
theorem cond_real_pos_eq_zero_of_le {α : Type*} [MeasurableSpace α]
    (P : Measure α) {B : Set α} (hB : MeasurableSet B) {K : α → ℝ}
    (hK : ∀ x ∈ B, K x ≤ 0) :
    (ProbabilityTheory.cond P B).real {x | 0 < K x} = 0 := by
  have h_empty : B ∩ {x | 0 < K x} = ∅ := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro hxB
    exact not_lt_of_ge (hK x hxB)
  simp [measureReal_def, ProbabilityTheory.cond_apply hB, h_empty]

end Papers.arxiv_2605_04232
