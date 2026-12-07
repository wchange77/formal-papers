module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hiroki Waida, Kimihiro Yamazaki, Atsushi
   Tokuhisa, Mutsuyo Wada, Yuichiro Wada, "Investigating Self-Supervised Image Denoising with
   Denaturation", arXiv:2405.01124 (v1), https://arxiv.org/abs/2405.01124. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_01124.NonAsymptoticBound

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Group.Convolution
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.Independence.InfinitePi

/-!
# Counterexamples, Expt. 1 Properties, and Joint Non-Vacuity Witnesses

Formalizes the sharpness counterexample for the missing dimension factor in Appendix A.2 Eq. (10),
mathematical sanity properties of the synthetic Expt. 1 setup in Section 6.1.1, and joint
non-degenerate 2D non-vacuity witnesses instantiating Proposition 1 and Theorem 1 from Waida et
al., *"Investigating Self-Supervised Image Denoising with Denaturation"* (`arXiv:2405.01124v1`,
CC BY 4.0) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2405_01124.counterexample_eq10_missing_dim_factor`: concrete 2D witness showing
  that Eq. (10) fails without the factor $d$ (`erm_time_shift_sq_le` holds sharply with equality).
- `Papers.arxiv_2405_01124.isProbabilityMeasure_poissonGaussianNoiseMeasure`,
  `Papers.arxiv_2405_01124.toyFastSpeed_mem_Ioc`,
  `Papers.arxiv_2405_01124.toySlowSpeed_mem_Ioc`,
  `Papers.arxiv_2405_01124.toyFastSpeed_24_lt_toySlowSpeed_24`,
  `Papers.arxiv_2405_01124.toyCleanRegion_zero_subset_mem`,
  `Papers.arxiv_2405_01124.toyCleanImage_range`: Section 6.1.1 Expt. 1 properties.
- `Papers.arxiv_2405_01124.exists_nonvacuous_prop1_witness`: non-degenerate 2D witness
  satisfying every hypothesis and conclusion of `guarantee_for_population_minimizer`.
- `Papers.arxiv_2405_01124.exists_nonvacuous_thm1_witness`: non-degenerate 2D witness satisfying
  every hypothesis and bound of `non_asymptotic_erm_bound`.
- `Papers.arxiv_2405_01124.exists_nonvacuous_thm1_witness_unbounded_off_tau`: 2D witness for
  `non_asymptotic_erm_bound` where `B₂ = 1 / 4 < ‖y q₀ 0‖` and `y` is unbounded on `[0, 1]` off
  `range τ`.

## Source correspondence

- Appendix A.2 (`\label{eq:proof theorem 1 eq 2}`, `main_arxiv_v3.tex:1578`):
  `counterexample_eq10_missing_dim_factor`.
- Section 6.1.1 (`eq: denatured image at time t`, `eq: definition of denaturing speed`):
  `isProbabilityMeasure_poissonGaussianNoiseMeasure`, `toyFastSpeed_mem_Ioc`,
  `toySlowSpeed_mem_Ioc`, `toyFastSpeed_24_lt_toySlowSpeed_24`, `toyCleanRegion_zero_subset_mem`,
  `toyCleanImage_range`.
- Section 4.1 (`thm:guarantee for population minimizer`) & Section 4.2
  (`thm:non-asymptotic theory`): `exists_nonvacuous_prop1_witness`,
  `exists_nonvacuous_thm1_witness`.

## Formalization notes

Eq. (10) in Appendix A.2 omits the ambient dimension factor $d$
required under coordinatewise $L$-Lipschitzness; see `counterexample_eq10_missing_dim_factor`.
-/

public section

noncomputable section

namespace Papers.arxiv_2405_01124

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

/-! ### Appendix A.2 Eq. (10) Counterexample for the Missing Dimension Factor -/

section Eq10Counterexample

/-- Concrete 2-dimensional witness ($d = 2, M = 1, N = 1, L = 1$) showing that the factor $d$
omitted in Appendix A.2 Eq. (10) is necessary: with
$f(\bm{u}, t) = (t, t)$, $\tau_0 = 1$, and $\bm{y}_{0,0} = \bm{0}$, the time-shift squared norm
is $2 > 1 = L^2 N^{-1} \sum_i \tau_i^2$, whereas `erm_time_shift_sq_le` holds sharply ($2 \le 2$).
-/
theorem counterexample_eq10_missing_dim_factor :
    let fHat : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2) :=
      fun _ t ↦ WithLp.toLp 2 fun _ ↦ t
    let y0 : Fin 1 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
    let τ : Fin 1 → ℝ := fun _ ↦ 1
    fHat ∈ lipschitzModelClass 2 1 ∧
    (∀ j, y0 j ∈ EuclideanSpace.unitCube 2) ∧
    (∀ i, τ i ∈ Icc (0 : ℝ) 1) ∧
    ‖ermPrediction y0 fHat -
        ((1 : ℝ) * (1 : ℝ))⁻¹ • ∑ j : Fin 1, ∑ i : Fin 1, fHat (y0 j) (τ i)‖ ^ 2 = 2 ∧
    (1 : ℝ) ^ 2 * ((1 : ℝ)⁻¹ * ∑ i : Fin 1, (τ i) ^ 2) <
      ‖ermPrediction y0 fHat -
        ((1 : ℝ) * (1 : ℝ))⁻¹ • ∑ j : Fin 1, ∑ i : Fin 1, fHat (y0 j) (τ i)‖ ^ 2 := by
  dsimp only
  have hfHat_mem :
      (fun (_ : EuclideanSpace ℝ (Fin 2)) (t : ℝ) ↦ WithLp.toLp 2 fun _ : Fin 2 ↦ t) ∈
        lipschitzModelClass 2 1 := by
    rw [lipschitzModelClass_def]
    refine ⟨by ext k; simp, fun k u₁ _ u₂ _ t₁ _ t₂ _ ↦ ?_⟩
    simp only [one_mul]
    calc |t₁ - t₂| = √((t₁ - t₂) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ √(‖u₁ - u₂‖ ^ 2 + |t₁ - t₂| ^ 2) := by
        rw [sq_abs]
        exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))
  have hnorm_sq :
      ‖ermPrediction (fun _ : Fin 1 ↦ (0 : EuclideanSpace ℝ (Fin 2)))
          (fun _ t ↦ WithLp.toLp 2 fun _ : Fin 2 ↦ t) -
        ((1 : ℝ) * (1 : ℝ))⁻¹ • ∑ _j : Fin 1, ∑ _i : Fin 1,
          WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 : ℝ))‖ ^ 2 = 2 := by
    rw [ermPrediction_def]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, mul_one, inv_one,
      one_smul]
    have h0 : WithLp.toLp 2 (fun _ : Fin 2 ↦ (0 : ℝ)) = 0 := by ext k; simp
    rw [h0, smul_zero, zero_sub, norm_neg, EuclideanSpace.norm_eq,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    norm_num [Fin.sum_univ_two]
  refine ⟨hfHat_mem, fun _ ↦ EuclideanSpace.zero_mem_unitCube 2, fun _ ↦ ⟨zero_le_one, le_rfl⟩,
    hnorm_sq, ?_⟩
  rw [hnorm_sq]
  norm_num

end Eq10Counterexample

/-! ### Section 6.1.1: Expt. 1 Noise Measure, Speed Schedules, and Toy Foreground -/

section Expt1Properties

/-- For any parameters $\lambda, x, \sigma \ge 0$, the Section 6.1.1 Poisson-Gaussian noise law
`poissonGaussianNoiseMeasure lam x σ` is a probability measure. -/
theorem isProbabilityMeasure_poissonGaussianNoiseMeasure (lam x σ : ℝ≥0) :
    IsProbabilityMeasure (poissonGaussianNoiseMeasure lam x σ) := by
  rw [poissonGaussianNoiseMeasure_def]
  have hmap :
      IsProbabilityMeasure
        ((poissonMeasure (lam * x)).map (fun z : ℕ ↦ (lam : ℝ)⁻¹ * (z : ℝ))) :=
    (Measure.isProbabilityMeasure_map_iff
      (measurable_const.mul measurable_from_top).aemeasurable).mpr inferInstance
  exact Measure.probabilitymeasure_of_probabilitymeasures_conv _ _

/-- For $0 < N$ and $i \le N$, the fast denaturation speed `toyFastSpeed N i` lies in
$(0, 1]$. -/
theorem toyFastSpeed_mem_Ioc {N i : ℕ} (hN : 0 < N) (hi : i ≤ N) :
    toyFastSpeed N i ∈ Ioc (0 : ℝ) 1 := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hle_N : (i : ℝ) ^ (1.1 : ℝ) ≤ (N : ℝ) ^ (1.1 : ℝ) :=
    Real.rpow_le_rpow (Nat.cast_nonneg i) (by exact_mod_cast hi) (by norm_num)
  have hexp_le : -((N : ℝ) ^ (1.1 : ℝ) * Real.log 2 / (N : ℝ)) ≤
      -((i : ℝ) ^ (1.1 : ℝ) * Real.log 2 / (N : ℝ)) := by gcongr
  rw [toyFastSpeed_def]
  refine ⟨(Real.exp_pos _).trans_le (Real.exp_le_exp.mpr hexp_le), Real.exp_le_one_iff.mpr ?_⟩
  exact neg_nonpos.mpr (div_nonneg (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg i) _)
    (Real.log_nonneg (by norm_num))) hN_pos.le)

/-- Auxiliary lower bound $\sqrt{e} \le \frac{\sqrt{i}}{N}(\sqrt{e} - e) + e$ for $0 < N$,
$i \le N$. -/
private lemma sqrt_exp_one_le_toySlow_arg {N i : ℕ} (hN : 0 < N) (hi : i ≤ N) :
    √(Real.exp 1) ≤ √(i : ℝ) * (√(Real.exp 1) - Real.exp 1) / (N : ℝ) + Real.exp 1 := by
  have he : (1 : ℝ) < Real.exp 1 := Real.one_lt_exp_iff.mpr one_pos
  have hsqrt_lt : √(Real.exp 1) < Real.exp 1 :=
    (Real.sqrt_lt_sqrt (by positivity) (by nlinarith)).trans_eq (Real.sqrt_sq (by positivity))
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have h1N : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hsqrt_le_N : √(i : ℝ) ≤ N :=
    ((Real.sqrt_le_sqrt (show (i : ℝ) ≤ N by exact_mod_cast hi)).trans
      (Real.sqrt_le_sqrt (show (N : ℝ) ≤ (N : ℝ) ^ 2 by nlinarith [h1N]))).trans_eq
      (Real.sqrt_sq hN_pos.le)
  have hmul : 1 * (√(Real.exp 1) - Real.exp 1) ≤
      (√(i : ℝ) / (N : ℝ)) * (√(Real.exp 1) - Real.exp 1) :=
    mul_le_mul_of_nonpos_right ((div_le_one hN_pos).mpr hsqrt_le_N) (sub_nonpos.mpr hsqrt_lt.le)
  linarith [show √(i : ℝ) * (√(Real.exp 1) - Real.exp 1) / (N : ℝ) =
    (√(i : ℝ) / (N : ℝ)) * (√(Real.exp 1) - Real.exp 1) by ring]

/-- For $0 < N$ and $i \le N$, the slow denaturation speed `toySlowSpeed N i` lies in $(0, 1]$
(in fact in $[1/2, 1]$). -/
theorem toySlowSpeed_mem_Ioc {N i : ℕ} (hN : 0 < N) (hi : i ≤ N) :
    toySlowSpeed N i ∈ Ioc (0 : ℝ) 1 := by
  rw [toySlowSpeed_def]
  have he : (1 : ℝ) < Real.exp 1 := Real.one_lt_exp_iff.mpr one_pos
  have hsqrt_gt1 : 1 < √(Real.exp 1) :=
    Real.sqrt_one.symm.trans_lt (Real.sqrt_lt_sqrt zero_le_one he)
  have hsqrt_lt : √(Real.exp 1) < Real.exp 1 :=
    (Real.sqrt_lt_sqrt (by positivity) (by nlinarith)).trans_eq (Real.sqrt_sq (by positivity))
  have harg_lower : 1 < √(i : ℝ) * (√(Real.exp 1) - Real.exp 1) / (N : ℝ) + Real.exp 1 :=
    hsqrt_gt1.trans_le (sqrt_exp_one_le_toySlow_arg hN hi)
  have harg_upper :
      √(i : ℝ) * (√(Real.exp 1) - Real.exp 1) / (N : ℝ) + Real.exp 1 ≤ Real.exp 1 := by
    have hnonpos : √(i : ℝ) * (√(Real.exp 1) - Real.exp 1) / (N : ℝ) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg _) (sub_nonpos.mpr hsqrt_lt.le))
        (Nat.cast_nonneg N)
    linarith
  exact ⟨Real.log_pos harg_lower,
    (Real.log_le_log (zero_lt_one.trans harg_lower) harg_upper).trans_eq (Real.log_exp 1)⟩

/-- At the end step $i = N = 24$ of Expt. 1, fast denaturation shrinks the ellipse semi-axis
strictly further than slow denaturation: `toyFastSpeed 24 24 < toySlowSpeed 24 24`. -/
theorem toyFastSpeed_24_lt_toySlowSpeed_24 : toyFastSpeed 24 24 < toySlowSpeed 24 24 := by
  have hfast : toyFastSpeed 24 24 < 1 / 2 := by
    rw [toyFastSpeed_def]
    have h11 : (1 : ℝ) < (24 : ℝ) ^ (0.1 : ℝ) := Real.one_lt_rpow (by norm_num) (by norm_num)
    have hpow_eq : (24 : ℝ) ^ (1.1 : ℝ) / (24 : ℝ) = (24 : ℝ) ^ (0.1 : ℝ) := by
      rw [show (1.1 : ℝ) = (0.1 : ℝ) + 1 by norm_num, Real.rpow_add (by norm_num), Real.rpow_one,
        mul_div_cancel_right₀ _ (by norm_num)]
    have hexp_lt : -((24 : ℝ) ^ (1.1 : ℝ) * Real.log 2 / (24 : ℝ)) < -Real.log 2 := by
      rw [neg_lt_neg_iff, mul_div_right_comm, hpow_eq]
      exact lt_mul_of_one_lt_left (Real.log_pos (by norm_num)) h11
    exact (Real.exp_lt_exp.mpr hexp_lt).trans_eq
      (by rw [Real.exp_neg, Real.exp_log (by norm_num), one_div])
  have hslow : 1 / 2 ≤ toySlowSpeed 24 24 := by
    rw [toySlowSpeed_def]
    have hsqrt_exp : √(Real.exp 1) = Real.exp (1 / 2) := by
      symm; rw [← Real.sqrt_sq (Real.exp_pos (1 / 2)).le, ← Real.exp_nat_mul]; norm_num
    have harg := sqrt_exp_one_le_toySlow_arg (N := 24) (i := 24) (by norm_num) le_rfl
    calc (1 / 2 : ℝ) = Real.log (Real.exp (1 / 2)) := (Real.log_exp _).symm
      _ = Real.log (√(Real.exp 1)) := by rw [hsqrt_exp]
      _ ≤ Real.log _ := Real.log_le_log (Real.sqrt_pos.mpr (Real.exp_pos 1)) harg
  exact hfast.trans_le hslow

/-- The center pixel `(97, 97)` lies in the initial foreground ellipse `toyCleanRegion 1`. -/
theorem toyCleanRegion_zero_subset_mem : (97, 97) ∈ toyCleanRegion 1 := by
  rw [toyCleanRegion_def]
  simp only [Set.mem_ofPred_eq, Nat.cast_ofNat, sub_self]
  norm_num

/-- Every pixel value of `toyCleanImage` is either foreground `175` or background `75`. -/
theorem toyCleanImage_range (q : ℝ) (a b : ℕ) :
    toyCleanImage q a b = 175 ∨ toyCleanImage q a b = 75 := by
  rw [toyCleanImage_def]
  split_ifs <;> simp

end Expt1Properties

/-! ### Concrete 2D Non-Degenerate Process for Proposition 1 and Theorem 1 -/

section NonVacuityWitness

private def witnessTauPMF : PMF ℕ :=
  ⟨fun k ↦ (2⁻¹ : ℝ≥0∞) ^ (k + 1), by
    refine CompleteLattice.summable.hasSum_iff.mpr ?_
    rw [ENNReal.tsum_geometric_add_one]
    have hsub : (1 - (2⁻¹ : ℝ≥0∞)) = 2⁻¹ := by
      rw [← ENNReal.inv_two_add_inv_two, ENNReal.add_sub_cancel_left (by simp)]
    rw [hsub, inv_inv]
    exact ENNReal.inv_mul_cancel (by simp) (by simp)⟩

private lemma witnessTauPMF_apply (k : ℕ) : witnessTauPMF k = (2⁻¹ : ℝ≥0∞) ^ (k + 1) := rfl

private def witnessP_τ : Measure ℕ := witnessTauPMF.toMeasure

private instance instIsProbabilityMeasureWitnessPTau : IsProbabilityMeasure witnessP_τ :=
  PMF.toMeasure.isProbabilityMeasure witnessTauPMF

private def witnessTau (k : ℕ) : ℝ := (2⁻¹ : ℝ) ^ (k + 1)

private def witnessBernoulliMeasure : Measure Bool :=
  bernoulliMeasure true false ⟨1 / 2, by constructor <;> norm_num⟩

private instance instIsProbabilityMeasureWitnessBernoulli :
    IsProbabilityMeasure witnessBernoulliMeasure := by
  unfold witnessBernoulliMeasure; infer_instance

private def witnessP_y : Measure (ℕ → Bool) :=
  Measure.infinitePi fun _ : ℕ ↦ witnessBernoulliMeasure

private instance instIsProbabilityMeasureWitnessPy : IsProbabilityMeasure witnessP_y := by
  unfold witnessP_y; infer_instance

private def witnessX0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 1 / 3]

private def witnessE0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 4, 0]

private def witnessNoise (b : Bool) : EuclideanSpace ℝ (Fin 2) :=
  cond b witnessE0 (-witnessE0)

private def witnessPhi (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (1 / (1 + max 0 t)) • x

private def witnessY (ω₁ : ℕ → Bool) (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  let _ := Classical.propDecidable
  witnessPhi witnessX0 t + (if t = 0 then witnessNoise (ω₁ 0) else 0) +
    ∑' k : ℕ, if t = witnessTau k then witnessNoise (ω₁ (k + 1)) else 0

private def witnessFStar (_ : EuclideanSpace ℝ (Fin 2)) (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  witnessPhi witnessX0 t

private lemma witnessTau_pos (k : ℕ) : 0 < witnessTau k := by
  dsimp [witnessTau]; positivity

private lemma witnessTau_le_half (k : ℕ) : witnessTau k ≤ 1 / 2 :=
  (pow_le_pow_of_le_one (by norm_num) (by norm_num)
    (Nat.succ_le_succ (Nat.zero_le k))).trans_eq (by norm_num)

private lemma witnessTau_mem_Ioc (k : ℕ) : witnessTau k ∈ Ioc (0 : ℝ) 1 :=
  ⟨witnessTau_pos k, (witnessTau_le_half k).trans (by norm_num)⟩

private lemma witnessTau_injective : Function.Injective witnessTau :=
  StrictAnti.injective fun _ _ hab ↦ pow_right_strictAnti₀ (by norm_num : (0 : ℝ) < 2⁻¹)
    (by norm_num : (2⁻¹ : ℝ) < 1) (Nat.succ_lt_succ hab)

private lemma witnessPhi_zero (x : EuclideanSpace ℝ (Fin 2)) : witnessPhi x 0 = x := by
  simp [witnessPhi]

private lemma continuous_witnessPhi (x : EuclideanSpace ℝ (Fin 2)) :
    Continuous (witnessPhi x) :=
  ((continuous_const (y := (1 : ℝ))).div
    (continuous_const.add (continuous_const.max continuous_id)) fun t ↦ by
      dsimp; linarith [le_max_left (0 : ℝ) t]).smul continuous_const

private lemma witnessY_zero (ω₁ : ℕ → Bool) :
    witnessY ω₁ 0 = witnessX0 + witnessNoise (ω₁ 0) := by
  dsimp [witnessY]
  have hzero (k : ℕ) : (if (0 : ℝ) = witnessTau k then witnessNoise (ω₁ (k + 1)) else 0) = 0 :=
    ite_eq_right_iff.mpr fun h ↦ absurd h.symm (witnessTau_pos k).ne'
  simp_rw [hzero, tsum_zero, add_zero, witnessPhi_zero, ite_true]

private lemma witnessY_tau (ω₁ : ℕ → Bool) (k : ℕ) :
    witnessY ω₁ (witnessTau k) =
      witnessPhi witnessX0 (witnessTau k) + witnessNoise (ω₁ (k + 1)) := by
  dsimp [witnessY]
  have htsum : (∑' j : ℕ, if witnessTau k = witnessTau j then
      witnessNoise (ω₁ (j + 1)) else 0) = witnessNoise (ω₁ (k + 1)) := by
    rw [tsum_eq_single k]
    · simp only [ite_true]
    · intro j hj
      exact ite_eq_right_iff.mpr fun h ↦ absurd (witnessTau_injective h.symm) hj
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h (witnessTau_pos k).ne', add_zero, htsum]

private lemma witnessY_other (ω₁ : ℕ → Bool) {t : ℝ} (ht0 : t ≠ 0)
    (htτ : ∀ k, t ≠ witnessTau k) : witnessY ω₁ t = witnessPhi witnessX0 t := by
  dsimp [witnessY]
  have hzero (k : ℕ) : (if t = witnessTau k then witnessNoise (ω₁ (k + 1)) else 0) = 0 :=
    ite_eq_right_iff.mpr fun h ↦ absurd h (htτ k)
  simp_rw [hzero, tsum_zero, add_zero]
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h ht0, add_zero]

private lemma witnessX0_norm_le_one : ‖witnessX0‖ ≤ 1 := by
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_one.mpr ?_
  dsimp [witnessX0]; norm_num [Fin.sum_univ_two]

private lemma witnessE0_norm : ‖witnessE0‖ = 1 / 4 := by
  rw [EuclideanSpace.norm_eq]; dsimp [witnessE0]; norm_num [Fin.sum_univ_two]
  rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num

private lemma witnessNoise_norm (b : Bool) : ‖witnessNoise b‖ = 1 / 4 := by
  cases b <;> simp [witnessNoise, witnessE0_norm]

private lemma witnessPhi_norm_le_one {t : ℝ} : ‖witnessPhi witnessX0 t‖ ≤ 1 := by
  dsimp [witnessPhi]
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  have hle : 1 / (1 + max 0 t) ≤ 1 := div_le_one_of_le₀
    (by linarith [le_max_left (0 : ℝ) t]) (by linarith [le_max_left (0 : ℝ) t])
  exact (mul_le_mul hle witnessX0_norm_le_one (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)

private lemma witnessY_zero_mem_unitCube (ω₁ : ℕ → Bool) :
    witnessY ω₁ 0 ∈ EuclideanSpace.unitCube 2 := by
  rw [witnessY_zero, EuclideanSpace.mem_unitCube_iff]
  intro k
  fin_cases k <;> cases ω₁ 0 <;> simp [witnessNoise, witnessX0, witnessE0] <;> norm_num

private lemma witnessY_norm_le (ω₁ : ℕ → Bool) (t : ℝ) : ‖witnessY ω₁ t‖ ≤ 3 / 2 := by
  by_cases ht0 : t = 0
  · subst ht0; rw [witnessY_zero]
    calc ‖witnessX0 + witnessNoise (ω₁ 0)‖ ≤ ‖witnessX0‖ + ‖witnessNoise (ω₁ 0)‖ :=
          norm_add_le _ _
      _ ≤ 1 + 1 / 4 := add_le_add witnessX0_norm_le_one (le_of_eq (witnessNoise_norm _))
      _ ≤ 3 / 2 := by norm_num
  · by_cases htτ : ∃ k, t = witnessTau k
    · obtain ⟨k, rfl⟩ := htτ; rw [witnessY_tau]
      calc ‖witnessPhi witnessX0 (witnessTau k) + witnessNoise (ω₁ (k + 1))‖
          ≤ ‖witnessPhi witnessX0 (witnessTau k)‖ + ‖witnessNoise (ω₁ (k + 1))‖ :=
            norm_add_le _ _
        _ ≤ 1 + 1 / 4 := add_le_add witnessPhi_norm_le_one (le_of_eq (witnessNoise_norm _))
        _ ≤ 3 / 2 := by norm_num
    · push Not at htτ
      rw [witnessY_other ω₁ ht0 htτ]
      exact witnessPhi_norm_le_one.trans (by norm_num)

private lemma measurable_witnessNoise_ite (t₀ : ℝ) (n : ℕ) :
    Measurable fun p : (ℕ → Bool) × ℝ ↦
      let _ := Classical.propDecidable
      if p.2 = t₀ then witnessNoise (p.1 n) else 0 :=
  Measurable.ite ((measurableSet_singleton t₀).preimage measurable_snd)
    ((Measurable.of_discrete (f := witnessNoise)).comp
      ((measurable_pi_apply n).comp measurable_fst)) measurable_const

private lemma measurable_witnessY_uncurry : Measurable (Function.uncurry witnessY) := by
  classical
  let tTerm : ℕ → (ℕ → Bool) × ℝ → EuclideanSpace ℝ (Fin 2) := fun k p ↦
    let _ := Classical.propDecidable
    if p.2 = witnessTau k then witnessNoise (p.1 (k + 1)) else 0
  have hsum_meas : Measurable fun p : (ℕ → Bool) × ℝ ↦ ∑' k : ℕ, tTerm k p := by
    refine measurable_of_tendsto_metrizable
      (f := fun n (p : (ℕ → Bool) × ℝ) ↦ ∑ k ∈ Finset.range n, tTerm k p)
      (fun n ↦ Finset.measurable_sum _ fun k _ ↦
        measurable_witnessNoise_ite (witnessTau k) (k + 1)) ?_
    rw [tendsto_pi_nhds]; intro p
    by_cases hτ : ∃ k₀, p.2 = witnessTau k₀
    · obtain ⟨k₀, hk₀⟩ := hτ
      have hne_zero (k : ℕ) (hk : k ≠ k₀) : tTerm k p = 0 := ite_eq_right_iff.mpr fun h ↦
        absurd (witnessTau_injective (hk₀.symm.trans h)) hk.symm
      rw [tsum_eq_single k₀ hne_zero]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop k₀] with n hn
      exact (Finset.sum_eq_single k₀ (fun k _ hk ↦ hne_zero k hk)
        fun hk0_mem ↦ absurd (Finset.mem_range.mpr hn) hk0_mem).symm
    · push Not at hτ
      have hzero (k : ℕ) : tTerm k p = 0 := ite_eq_right_iff.mpr fun h ↦ absurd h (hτ k)
      simp only [hzero, Finset.sum_const_zero, tsum_zero, tendsto_const_nhds]
  have heq : Function.uncurry witnessY = fun p ↦ witnessPhi witnessX0 p.2 +
      (let _ := Classical.propDecidable; if p.2 = 0 then witnessNoise (p.1 0) else 0) +
      ∑' k, tTerm k p := rfl
  rw [heq]
  exact (((continuous_witnessPhi witnessX0).measurable.comp measurable_snd).add
    (measurable_witnessNoise_ite 0 0)).add hsum_meas

private lemma witnessNoise_integrable (n : ℕ) :
    Integrable (fun ω₁ : ℕ → Bool ↦ witnessNoise (ω₁ n)) witnessP_y :=
  Integrable.of_bound
    ((Measurable.of_discrete (f := witnessNoise)).comp
      (measurable_pi_apply n)).aestronglyMeasurable
    (1 / 4) (ae_of_all _ fun _ ↦ (witnessNoise_norm _).le)

private lemma integral_witnessNoise (n : ℕ) :
    (∫ ω₁ : ℕ → Bool, witnessNoise (ω₁ n) ∂witnessP_y) = 0 := by
  have hmap : witnessP_y.map (fun ω₁ : ℕ → Bool ↦ ω₁ n) = witnessBernoulliMeasure := by
    unfold witnessP_y
    exact Measure.infinitePi_map_eval (fun _ : ℕ ↦ witnessBernoulliMeasure) n
  have hg_sm : StronglyMeasurable witnessNoise :=
    (Measurable.of_discrete (f := witnessNoise)).stronglyMeasurable
  rw [← integral_map_of_stronglyMeasurable (measurable_pi_apply n) hg_sm, hmap]
  dsimp [witnessBernoulliMeasure]
  rw [integral_bernoulliMeasure]
  norm_num [witnessNoise, smul_neg]

private lemma witnessY_integrable_and_mean (t : ℝ) :
    Integrable (fun ω₁ ↦ witnessY ω₁ t) witnessP_y ∧
      (∫ ω₁, witnessY ω₁ t ∂witnessP_y) = witnessPhi witnessX0 t := by
  by_cases ht0 : t = 0
  · subst ht0
    have heq : (fun ω₁ ↦ witnessY ω₁ 0) = fun ω₁ ↦ witnessX0 + witnessNoise (ω₁ 0) :=
      funext witnessY_zero
    rw [heq, witnessPhi_zero]
    exact ⟨(integrable_const _).add (witnessNoise_integrable 0),
      by rw [integral_add (integrable_const _) (witnessNoise_integrable 0), integral_const,
        probReal_univ, one_smul, integral_witnessNoise 0, add_zero]⟩
  · by_cases htτ : ∃ k, t = witnessTau k
    · obtain ⟨k, rfl⟩ := htτ
      have heq : (fun ω₁ ↦ witnessY ω₁ (witnessTau k)) =
          fun ω₁ ↦ witnessPhi witnessX0 (witnessTau k) + witnessNoise (ω₁ (k + 1)) :=
        funext (fun ω₁ ↦ witnessY_tau ω₁ k)
      rw [heq]
      exact ⟨(integrable_const _).add (witnessNoise_integrable (k + 1)),
        by rw [integral_add (integrable_const _) (witnessNoise_integrable (k + 1)),
          integral_const, probReal_univ, one_smul, integral_witnessNoise (k + 1), add_zero]⟩
    · push Not at htτ
      have heq : (fun ω₁ ↦ witnessY ω₁ t) = fun _ ↦ witnessPhi witnessX0 t :=
        funext (fun ω₁ ↦ witnessY_other ω₁ ht0 htτ)
      rw [heq]
      exact ⟨integrable_const _, by rw [integral_const, probReal_univ, one_smul]⟩

private lemma witnessY_indepFun {t t' : ℝ} (hne : t ≠ t') :
    IndepFun (fun ω₁ ↦ witnessY ω₁ t) (fun ω₁ ↦ witnessY ω₁ t') witnessP_y := by
  have hiIndep : iIndepFun (fun n (ω₁ : ℕ → Bool) ↦ ω₁ n) witnessP_y := by
    unfold witnessP_y; exact iIndepFun_infinitePi (fun _ ↦ measurable_id)
  have hmap_pair (n m : ℕ) (hnm : n ≠ m) (g₁ g₂ : Bool → EuclideanSpace ℝ (Fin 2)) :
      IndepFun (fun ω₁ ↦ g₁ (ω₁ n)) (fun ω₁ ↦ g₂ (ω₁ m)) witnessP_y :=
    (hiIndep.indepFun hnm).comp Measurable.of_discrete Measurable.of_discrete
  by_cases ht0 : t = 0
  · subst ht0; simp_rw [witnessY_zero]
    by_cases ht'τ : ∃ k, t' = witnessTau k
    · obtain ⟨k, rfl⟩ := ht'τ; simp_rw [witnessY_tau]
      exact hmap_pair 0 (k + 1) (Nat.zero_ne_add_one k)
        (fun b ↦ witnessX0 + witnessNoise b)
        (fun b ↦ witnessPhi witnessX0 (witnessTau k) + witnessNoise b)
    · push Not at ht'τ; simp_rw [witnessY_other _ hne.symm ht'τ]; exact indepFun_const_right _ _
  · by_cases htτ : ∃ k, t = witnessTau k
    · obtain ⟨k, rfl⟩ := htτ; simp_rw [witnessY_tau]
      by_cases ht'0 : t' = 0
      · subst ht'0; simp_rw [witnessY_zero]
        exact hmap_pair (k + 1) 0 (Nat.add_one_ne_zero k)
          (fun b ↦ witnessPhi witnessX0 (witnessTau k) + witnessNoise b)
          (fun b ↦ witnessX0 + witnessNoise b)
      · by_cases ht'τ : ∃ k', t' = witnessTau k'
        · obtain ⟨k', rfl⟩ := ht'τ; simp_rw [witnessY_tau]
          exact hmap_pair (k + 1) (k' + 1)
            (Nat.succ_ne_succ_iff.mpr fun h ↦ hne (congrArg witnessTau h))
            (fun b ↦ witnessPhi witnessX0 (witnessTau k) + witnessNoise b)
            (fun b ↦ witnessPhi witnessX0 (witnessTau k') + witnessNoise b)
        · push Not at ht'τ; simp_rw [witnessY_other _ ht'0 ht'τ]; exact indepFun_const_right _ _
    · push Not at htτ; simp_rw [witnessY_other _ ht0 htτ]; exact indepFun_const_left _ _

private lemma denaturationDataAssumption_witness :
    denaturationDataAssumption witnessP_y 1 witnessY witnessPhi witnessX0 := by
  rw [denaturationDataAssumption_def]
  exact ⟨fun t _ ↦ witnessY_integrable_and_mean t,
    fun x ↦ (continuous_witnessPhi x).continuousWithinAt,
    fun t _ t' _ hne ↦ witnessY_indepFun hne⟩

private lemma witnessP_τ_pos_Ioo (ε : ℝ) (hε : 0 < ε) :
    0 < witnessP_τ {ω₂ | witnessTau ω₂ ∈ Ioo (0 : ℝ) ε} := by
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (2⁻¹ : ℝ) < 1)
  have hk_mem : k ∈ {ω₂ | witnessTau ω₂ ∈ Ioo (0 : ℝ) ε} := ⟨witnessTau_pos k, by
    dsimp [witnessTau]
    calc (2⁻¹ : ℝ) ^ (k + 1) = 2⁻¹ * (2⁻¹ : ℝ) ^ k := by ring
      _ ≤ 1 * (2⁻¹ : ℝ) ^ k := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ < ε := by simpa using hk⟩
  have hpos : 0 < witnessP_τ {k} := by
    rw [witnessP_τ, PMF.toMeasure_apply_singleton witnessTauPMF k (MeasurableSet.singleton k),
      witnessTauPMF_apply]
    exact ENNReal.pow_pos (by norm_num) _
  exact hpos.trans_le (measure_mono (Set.singleton_subset_iff.mpr hk_mem))

private lemma witnessY_prod_memLp :
    MemLp (fun p : (ℕ → Bool) × ℕ ↦ witnessY p.1 (witnessTau p.2)) 2
      (witnessP_y.prod witnessP_τ) :=
  MemLp.of_bound
    (measurable_witnessY_uncurry.comp (measurable_fst.prodMk
      ((Measurable.of_discrete (f := witnessTau)).comp measurable_snd))).aestronglyMeasurable
    (3 / 2) (ae_of_all _ fun p ↦ witnessY_norm_le p.1 (witnessTau p.2))

private lemma witnessPhi_prod_memLp :
    MemLp (fun p : (ℕ → Bool) × ℕ ↦ witnessPhi witnessX0 (witnessTau p.2)) 2
      (witnessP_y.prod witnessP_τ) :=
  MemLp.of_bound
    ((continuous_witnessPhi witnessX0).measurable.comp
      ((Measurable.of_discrete (f := witnessTau)).comp measurable_snd)).aestronglyMeasurable
    1 (ae_of_all _ fun _ ↦ witnessPhi_norm_le_one)

private lemma witnessFStar_isPopulationRiskMinimizer :
    IsPopulationRiskMinimizer (witnessP_y.prod witnessP_τ)
      (fun p t ↦ witnessY p.1 t) (fun p ↦ witnessTau p.2) witnessFStar := by
  rw [isPopulationRiskMinimizer_def]
  refine ⟨(continuous_witnessPhi witnessX0).measurable.comp measurable_snd, fun f hf_meas ↦ ?_⟩
  by_cases htop :
      (∫⁻ p : (ℕ → Bool) × ℕ,
        ENNReal.ofReal (‖f (witnessY p.1 0) (witnessTau p.2) -
          witnessY p.1 (witnessTau p.2)‖ ^ 2) ∂(witnessP_y.prod witnessP_τ)) = ⊤
  · rw [htop]; exact le_top
  · have hy0_meas : Measurable fun p : (ℕ → Bool) × ℕ ↦ witnessY p.1 0 :=
      (measurable_witnessY_uncurry.comp
        (measurable_id.prodMk (measurable_const (a := (0 : ℝ))))).comp measurable_fst
    have hf_eval_meas :
        Measurable fun p : (ℕ → Bool) × ℕ ↦ f (witnessY p.1 0) (witnessTau p.2) :=
      hf_meas.comp
        (hy0_meas.prodMk ((Measurable.of_discrete (f := witnessTau)).comp measurable_snd))
    have hdiff_aesm : AEStronglyMeasurable
        (fun p : (ℕ → Bool) × ℕ ↦
          f (witnessY p.1 0) (witnessTau p.2) - witnessY p.1 (witnessTau p.2))
        (witnessP_y.prod witnessP_τ) :=
      hf_eval_meas.aestronglyMeasurable.sub witnessY_prod_memLp.aestronglyMeasurable
    have hdiff_int_sq : Integrable
        (fun p : (ℕ → Bool) × ℕ ↦
          ‖f (witnessY p.1 0) (witnessTau p.2) - witnessY p.1 (witnessTau p.2)‖ ^ 2)
        (witnessP_y.prod witnessP_τ) :=
      ⟨hdiff_aesm.norm.pow 2, (hasFiniteIntegral_iff_ofReal
        (Eventually.of_forall fun _ ↦ sq_nonneg _)).mpr (lt_top_iff_ne_top.mpr htop)⟩
    have hf_lp : MemLp (fun p : (ℕ → Bool) × ℕ ↦ f (witnessY p.1 0) (witnessTau p.2)) 2
        (witnessP_y.prod witnessP_τ) := by
      have heq : (fun p : (ℕ → Bool) × ℕ ↦ f (witnessY p.1 0) (witnessTau p.2)) =
          fun p ↦ (f (witnessY p.1 0) (witnessTau p.2) - witnessY p.1 (witnessTau p.2)) +
            witnessY p.1 (witnessTau p.2) := funext fun _ ↦ (sub_add_cancel _ _).symm
      rw [heq]
      exact ((memLp_two_iff_integrable_sq_norm hdiff_aesm).mpr hdiff_int_sq).add
        witnessY_prod_memLp
    have hfStar_diff_lp := witnessPhi_prod_memLp.sub witnessY_prod_memLp
    have hfStar_sq_int : Integrable
        (fun p : (ℕ → Bool) × ℕ ↦
          ‖witnessFStar (witnessY p.1 0) (witnessTau p.2) - witnessY p.1 (witnessTau p.2)‖ ^ 2)
        (witnessP_y.prod witnessP_τ) :=
      (memLp_two_iff_integrable_sq_norm hfStar_diff_lp.aestronglyMeasurable).mp hfStar_diff_lp
    rw [← ofReal_integral_eq_lintegral_ofReal hfStar_sq_int
        (Eventually.of_forall fun _ ↦ sq_nonneg _),
      ← ofReal_integral_eq_lintegral_ofReal hdiff_int_sq
        (Eventually.of_forall fun _ ↦ sq_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    simpa only [populationTimeAwareLoss_def] using
      populationTimeAwareLoss_le_of_ae_eq_denaturation witnessP_y witnessP_τ
        (fStar := witnessFStar) (f := f) denaturationDataAssumption_witness
        (ae_of_all _ fun ω₂ ↦ witnessTau_mem_Ioc ω₂)
        witnessY_prod_memLp witnessPhi_prod_memLp (ae_of_all _ fun _ ↦ rfl) hf_meas hf_lp

private lemma witnessP_τ_real_zero_pos : 0 < witnessP_τ.real {0} := by
  rw [measureReal_def, witnessP_τ,
    PMF.toMeasure_apply_singleton witnessTauPMF 0 (MeasurableSet.singleton 0),
    witnessTauPMF_apply]
  norm_num

private lemma witness_noise_sq_zero_pos :
    0 < ∫ ω₁ : ℕ → Bool, ‖witnessY ω₁ 0 - witnessPhi witnessX0 0‖ ^ 2 ∂witnessP_y := by
  have heq : (fun ω₁ : ℕ → Bool ↦ ‖witnessY ω₁ 0 - witnessPhi witnessX0 0‖ ^ 2) =
      fun _ ↦ (1 / 4 : ℝ) ^ 2 := funext fun ω₁ ↦ by
    rw [witnessY_zero, witnessPhi_zero, add_sub_cancel_left, witnessNoise_norm]
  rw [heq, integral_const, probReal_univ, one_smul]; norm_num

private lemma witness_noise_sq_tau_pos (ω₂ : ℕ) :
    0 < ∫ ω₁ : ℕ → Bool,
      ‖witnessY ω₁ (witnessTau ω₂) - witnessPhi witnessX0 (witnessTau ω₂)‖ ^ 2 ∂witnessP_y := by
  have heq : (fun ω₁ : ℕ → Bool ↦
      ‖witnessY ω₁ (witnessTau ω₂) - witnessPhi witnessX0 (witnessTau ω₂)‖ ^ 2) =
      fun _ ↦ (1 / 4 : ℝ) ^ 2 := funext fun ω₁ ↦ by
    rw [witnessY_tau, add_sub_cancel_left, witnessNoise_norm]
  rw [heq, integral_const, probReal_univ, one_smul]; norm_num

private lemma witness_denaturationGap_pos :
    0 < denaturationGap witnessP_τ witnessPhi witnessTau witnessX0 := by
  rw [denaturationGap_def]
  let c : ℝ := ∫ ω₂ : ℕ, 1 / (1 + max 0 (witnessTau ω₂)) ∂witnessP_τ
  have hc_int : Integrable (fun ω₂ : ℕ ↦ 1 / (1 + max 0 (witnessTau ω₂))) witnessP_τ :=
    Integrable.of_bound (Measurable.of_discrete).aestronglyMeasurable 1 (ae_of_all _ fun ω₂ ↦ by
      rw [Real.norm_of_nonneg (by positivity)]
      exact div_le_one_of_le₀ (by linarith [le_max_left (0 : ℝ) (witnessTau ω₂)])
        (by linarith [le_max_left (0 : ℝ) (witnessTau ω₂)]))
  have hint_eq : (∫ ω₂ : ℕ, witnessPhi witnessX0 (witnessTau ω₂) ∂witnessP_τ) = c • witnessX0 :=
    integral_smul_const (fun ω₂ : ℕ ↦ 1 / (1 + max 0 (witnessTau ω₂))) witnessX0
  have hcoeff_lt : c < 1 := by
    let g : ℕ → ℝ := fun ω₂ ↦ 1 - 1 / (1 + max 0 (witnessTau ω₂))
    have hg_nn : ∀ ω₂, 0 ≤ g ω₂ := fun ω₂ ↦ sub_nonneg.mpr <| div_le_one_of_le₀
      (by linarith [le_max_left (0 : ℝ) (witnessTau ω₂)])
      (by linarith [le_max_left (0 : ℝ) (witnessTau ω₂)])
    have h0_pos : 0 < g 0 := by
      dsimp [g, witnessTau]; rw [max_eq_right (by norm_num : (0 : ℝ) ≤ (2⁻¹ : ℝ) ^ 1)]; norm_num
    have hset : g 0 * witnessP_τ.real {0} = ∫ ω₂ in {0}, g ω₂ ∂witnessP_τ := by
      rw [integral_singleton, smul_eq_mul, mul_comm]
    have hpos_int : 0 < ∫ ω₂, g ω₂ ∂witnessP_τ :=
      (mul_pos h0_pos witnessP_τ_real_zero_pos).trans_le (hset.symm ▸
        setIntegral_le_integral ((integrable_const 1).sub hc_int) (ae_of_all _ hg_nn))
    rw [integral_sub (integrable_const 1) hc_int, integral_const, probReal_univ, smul_eq_mul,
      mul_one] at hpos_int
    linarith
  rw [hint_eq]
  have hne : c • witnessX0 - witnessX0 ≠ 0 := fun h0 ↦ by
    have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply, witnessX0,
      Matrix.cons_val_zero] at hcoord
    nlinarith
  exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hne)

private lemma witness_tau_sq_integral_pos :
    0 < ∫ ω₂ : ℕ, (witnessTau ω₂) ^ 2 ∂witnessP_τ := by
  have hg_int : Integrable (fun ω₂ : ℕ ↦ (witnessTau ω₂) ^ 2) witnessP_τ :=
    Integrable.of_bound (Measurable.of_discrete).aestronglyMeasurable 1 (ae_of_all _ fun ω₂ ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      nlinarith [witnessTau_pos ω₂, witnessTau_le_half ω₂])
  have hset : (witnessTau 0) ^ 2 * witnessP_τ.real {0} =
      ∫ ω₂ in ({0} : Set ℕ), (witnessTau ω₂) ^ 2 ∂witnessP_τ := by
    rw [integral_singleton, smul_eq_mul, mul_comm]
  exact (mul_pos (sq_pos_of_pos (witnessTau_pos 0)) witnessP_τ_real_zero_pos).trans_le
    (hset.symm ▸ setIntegral_le_integral hg_int (ae_of_all _ fun _ ↦ sq_nonneg _))

/-- Joint non-vacuity witness for Proposition 1 (`guarantee_for_population_minimizer`): exhibits a
concrete 2-dimensional denatured noisy process `(P_y, P_τ, y, τ, φ, x₀, fStar)` satisfying every
hypothesis of `guarantee_for_population_minimizer`, strict non-degeneracy of both measurement
noise and denaturation gap, and the clean-image recovery conclusions. -/
theorem exists_nonvacuous_prop1_witness :
    ∃ (P_y : Measure (ℕ → Bool)) (P_τ : Measure ℕ),
      IsProbabilityMeasure P_y ∧ IsProbabilityMeasure P_τ ∧
      ∃ (y : (ℕ → Bool) → ℝ → EuclideanSpace ℝ (Fin 2)) (τ : ℕ → ℝ)
        (φ : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2))
        (x₀ : EuclideanSpace ℝ (Fin 2))
        (fStar : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2)),
        denaturationDataAssumption P_y 1 y φ x₀ ∧
        φ x₀ 0 = x₀ ∧
        (∀ᵐ ω₂ ∂P_τ, τ ω₂ ∈ Ioc (0 : ℝ) 1) ∧
        Measurable τ ∧
        (∀ ε : ℝ, 0 < ε → 0 < P_τ {ω₂ | τ ω₂ ∈ Ioo (0 : ℝ) ε}) ∧
        Measurable (φ x₀) ∧
        MemLp (fun p : (ℕ → Bool) × ℕ ↦ y p.1 (τ p.2)) 2 (P_y.prod P_τ) ∧
        MemLp (fun p : (ℕ → Bool) × ℕ ↦ φ x₀ (τ p.2)) 2 (P_y.prod P_τ) ∧
        IsPopulationRiskMinimizer (P_y.prod P_τ) (fun p t ↦ y p.1 t) (fun p ↦ τ p.2) fStar ∧
        (∀ᵐ ω₁ ∂P_y, ContinuousWithinAt (fStar (y ω₁ 0)) (Ici (0 : ℝ)) 0) ∧
        (0 < ∫ ω₁, ‖y ω₁ 0 - φ x₀ 0‖ ^ 2 ∂P_y) ∧
        (∀ᵐ ω₂ ∂P_τ, 0 < ∫ ω₁, ‖y ω₁ (τ ω₂) - φ x₀ (τ ω₂)‖ ^ 2 ∂P_y) ∧
        (0 < denaturationGap P_τ φ τ x₀) ∧
        (∀ᵐ ω₁ ∂P_y, fStar (y ω₁ 0) 0 = x₀) ∧
        (∫ ω₁, fStar (y ω₁ 0) 0 ∂P_y) = x₀ := by
  have hrec := guarantee_for_population_minimizer witnessP_y witnessP_τ
    denaturationDataAssumption_witness (witnessPhi_zero witnessX0)
    (ae_of_all _ witnessTau_mem_Ioc) Measurable.of_discrete witnessP_τ_pos_Ioo
    (continuous_witnessPhi witnessX0).measurable witnessY_prod_memLp witnessPhi_prod_memLp
    witnessFStar_isPopulationRiskMinimizer
    (ae_of_all _ fun _ ↦ (continuous_witnessPhi witnessX0).continuousWithinAt)
  exact ⟨witnessP_y, witnessP_τ, instIsProbabilityMeasureWitnessPy,
    instIsProbabilityMeasureWitnessPTau,
    witnessY, witnessTau, witnessPhi, witnessX0, witnessFStar,
    denaturationDataAssumption_witness, witnessPhi_zero witnessX0,
    ae_of_all _ witnessTau_mem_Ioc, Measurable.of_discrete, witnessP_τ_pos_Ioo,
    (continuous_witnessPhi witnessX0).measurable, witnessY_prod_memLp, witnessPhi_prod_memLp,
    witnessFStar_isPopulationRiskMinimizer,
    ae_of_all _ fun _ ↦ (continuous_witnessPhi witnessX0).continuousWithinAt,
    witness_noise_sq_zero_pos, ae_of_all _ witness_noise_sq_tau_pos, witness_denaturationGap_pos,
    hrec.1, hrec.2⟩

/-- Joint non-vacuity witness for Theorem 1 (`non_asymptotic_erm_bound`): exhibits a concrete
2-dimensional denatured noisy process `(P_y, P_τ, y, τ, φ, x₀)` with $L = 1$ and $B_2 = 3/2$
satisfying every hypothesis of `non_asymptotic_erm_bound`, strict non-degeneracy of the noise,
denaturation gap, and second moment $\mathbb{E}[\tau^2]$, and directly instantiates the Theorem 1
concentration bound. -/
theorem exists_nonvacuous_thm1_witness :
    ∃ (P_y : Measure (ℕ → Bool)) (P_τ : Measure ℕ),
      IsProbabilityMeasure P_y ∧ IsProbabilityMeasure P_τ ∧
      ∃ (y : (ℕ → Bool) → ℝ → EuclideanSpace ℝ (Fin 2)) (τ : ℕ → ℝ)
        (φ : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2))
        (x₀ : EuclideanSpace ℝ (Fin 2)),
        denaturationDataAssumption P_y 1 y φ x₀ ∧
        Measurable (Function.uncurry y) ∧
        (∀ ω₁, y ω₁ 0 ∈ EuclideanSpace.unitCube 2) ∧
        (∀ᵐ q ∂(P_y.prod P_τ), ‖y q.1 (τ q.2)‖ ≤ 3 / 2) ∧
        Measurable τ ∧
        (∀ ω₂, τ ω₂ ∈ Icc (0 : ℝ) 1) ∧
        (0 < ∫ ω₁, ‖y ω₁ 0 - φ x₀ 0‖ ^ 2 ∂P_y) ∧
        (0 < denaturationGap P_τ φ τ x₀) ∧
        (0 < ∫ ω₂, (τ ω₂) ^ 2 ∂P_τ) ∧
        (∃ C > 0, ∀ {M N : ℕ}, 1 ≤ M → 1 ≤ N → ∀ {δ : ℝ}, 0 < δ → δ ≤ 1 →
          1 - 4 * δ ≤
            ((Measure.pi fun _ : Fin M ↦ P_y).prod
              (Measure.pi fun _ : Fin N ↦ P_τ)).real
              {p : (Fin M → ℕ → Bool) × (Fin N → ℕ) |
                ∀ fHat, IsEmpiricalRiskMinimizer 1
                  (fun j ↦ y (p.1 j) 0) (fun i ↦ τ (p.2 i))
                  (fun j i ↦ y (p.1 j) (τ (p.2 i))) fHat →
                ‖ermPrediction (fun j ↦ y (p.1 j) 0) fHat - x₀‖ ^ 2 ≤
                  C * (approximationError (P_y.prod P_τ) (fun q t ↦ y q.1 t)
                      (fun q ↦ τ q.2) 1 +
                    denaturationGap P_τ φ τ x₀ +
                    (1 : ℝ) ^ 2 * (∫ ω₂, (τ ω₂) ^ 2 ∂P_τ) +
                    (N : ℝ) ^ (-(1 / 2 : ℝ)) +
                    √((min (M : ℝ) (N : ℝ))⁻¹ * Real.log ((M : ℝ) / δ)))}) := by
  have hy_bdd : ∀ᵐ q ∂(witnessP_y.prod witnessP_τ),
      ‖witnessY q.1 (witnessTau q.2)‖ ≤ 3 / 2 :=
    ae_of_all _ fun q ↦ witnessY_norm_le q.1 (witnessTau q.2)
  have hbd := non_asymptotic_erm_bound witnessP_y witnessP_τ (L := 1) (B₂ := 3 / 2)
    one_pos (by norm_num) denaturationDataAssumption_witness measurable_witnessY_uncurry
    witnessY_zero_mem_unitCube Measurable.of_discrete
    (fun ω₂ ↦ ⟨(witnessTau_mem_Ioc ω₂).1.le, (witnessTau_mem_Ioc ω₂).2⟩) hy_bdd
  exact ⟨witnessP_y, witnessP_τ, instIsProbabilityMeasureWitnessPy,
    instIsProbabilityMeasureWitnessPTau,
    witnessY, witnessTau, witnessPhi, witnessX0,
    denaturationDataAssumption_witness, measurable_witnessY_uncurry,
    witnessY_zero_mem_unitCube, hy_bdd, Measurable.of_discrete,
    (fun ω₂ ↦ ⟨(witnessTau_mem_Ioc ω₂).1.le, (witnessTau_mem_Ioc ω₂).2⟩),
    witness_noise_sq_zero_pos, witness_denaturationGap_pos, witness_tau_sq_integral_pos, hbd⟩

private lemma indepFun_snd {α β γ₁ γ₂ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ₁] [MeasurableSpace γ₂] {μ : Measure α} [IsProbabilityMeasure μ]
    {ν : Measure β} [SFinite ν] {f : β → γ₁} {g : β → γ₂} (hf : Measurable f)
    (hg : Measurable g) (h : f ⟂ᵢ[ν] g) :
    (fun p : α × β ↦ f p.2) ⟂ᵢ[μ.prod ν] fun p : α × β ↦ g p.2 := by
  rw [indepFun_iff_measure_inter_preimage_eq_mul] at h ⊢
  intro s t hs ht
  have hs' : MeasurableSet (f ⁻¹' s) := hf hs
  have ht' : MeasurableSet (g ⁻¹' t) := hg ht
  rw [show ((fun p : α × β ↦ f p.2) ⁻¹' s) ∩ ((fun p : α × β ↦ g p.2) ⁻¹' t) =
      univ ×ˢ (f ⁻¹' s ∩ g ⁻¹' t) by ext; simp,
    show (fun p : α × β ↦ f p.2) ⁻¹' s = univ ×ˢ (f ⁻¹' s) by ext; simp,
    show (fun p : α × β ↦ g p.2) ⁻¹' t = univ ×ˢ (g ⁻¹' t) by ext; simp,
    Measure.prod_prod, Measure.prod_prod, Measure.prod_prod, measure_univ, h s t hs ht]
  simp only [one_mul]

private def unbddP_y : Measure (ℝ × (ℕ → Bool)) := (gaussianReal 0 1).prod witnessP_y

private instance instIsProbabilityMeasureUnbddPy : IsProbabilityMeasure unbddP_y := by
  unfold unbddP_y; infer_instance

private def unbddP_τ : Measure Unit := Measure.dirac ()

private instance instIsProbabilityMeasureUnbddPTau : IsProbabilityMeasure unbddP_τ := by
  unfold unbddP_τ; infer_instance

private def unbddTau (_ : Unit) : ℝ := 1 / 2

private def unbddPhi (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  max 0 (1 - 2 * t) • x

private def unbddE : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]

private lemma unbddE_norm : ‖unbddE‖ = 1 := by
  rw [EuclideanSpace.norm_eq]; dsimp [unbddE]; norm_num [Fin.sum_univ_two]

private def unbddY (q : ℝ × (ℕ → Bool)) (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  let _ := Classical.propDecidable
  unbddPhi witnessX0 t + (if t = 0 then witnessNoise (q.2 0) else 0) +
    (if t = 1 / 2 then witnessNoise (q.2 1) else 0) + (if t = 1 then q.1 • unbddE else 0)

private lemma unbddY_zero (q : ℝ × (ℕ → Bool)) :
    unbddY q 0 = witnessX0 + witnessNoise (q.2 0) := by
  dsimp [unbddY, unbddPhi]
  rw [show max (0 : ℝ) (1 - 2 * 0) = 1 by norm_num, one_smul,
    ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
    ite_eq_right_iff.mpr fun h ↦ by norm_num at h,
    ite_eq_right_iff.mpr fun h ↦ by norm_num at h, add_zero, add_zero]

private lemma unbddY_half (q : ℝ × (ℕ → Bool)) :
    unbddY q (1 / 2) = witnessNoise (q.2 1) := by
  dsimp [unbddY, unbddPhi]
  rw [show max (0 : ℝ) (1 - 2 * (1 / 2 : ℝ)) = 0 by norm_num, zero_smul,
    ite_eq_right_iff.mpr fun h ↦ by norm_num at h,
    ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
    ite_eq_right_iff.mpr fun h ↦ by norm_num at h]
  simp only [add_zero, zero_add]

private lemma unbddY_one (q : ℝ × (ℕ → Bool)) :
    unbddY q 1 = q.1 • unbddE := by
  dsimp [unbddY, unbddPhi]
  rw [show max (0 : ℝ) (1 - 2 * (1 : ℝ)) = 0 by norm_num, zero_smul,
    ite_eq_right_iff.mpr fun h ↦ by norm_num at h,
    ite_eq_right_iff.mpr fun h ↦ by norm_num at h,
    ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
  simp only [add_zero, zero_add]

private lemma unbddY_other (q : ℝ × (ℕ → Bool)) {t : ℝ} (ht0 : t ≠ 0) (ht2 : t ≠ 1 / 2)
    (ht1 : t ≠ 1) : unbddY q t = unbddPhi witnessX0 t := by
  dsimp [unbddY]
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h ht0, ite_eq_right_iff.mpr fun h ↦ absurd h ht2,
    ite_eq_right_iff.mpr fun h ↦ absurd h ht1, add_zero, add_zero, add_zero]

private lemma continuous_unbddPhi (x : EuclideanSpace ℝ (Fin 2)) : Continuous (unbddPhi x) :=
  (continuous_const.max (continuous_const.sub (continuous_const.mul continuous_id))).smul
    continuous_const

private lemma measurable_unbddY_uncurry : Measurable (Function.uncurry unbddY) := by
  classical
  have hphi : Measurable fun p : (ℝ × (ℕ → Bool)) × ℝ ↦ unbddPhi witnessX0 p.2 :=
    (continuous_unbddPhi witnessX0).measurable.comp measurable_snd
  have h0 : Measurable fun p : (ℝ × (ℕ → Bool)) × ℝ ↦
      if p.2 = 0 then witnessNoise (p.1.2 0) else 0 :=
    Measurable.ite ((measurableSet_singleton 0).preimage measurable_snd)
      ((Measurable.of_discrete (f := witnessNoise)).comp
        ((measurable_pi_apply 0).comp (measurable_snd.comp measurable_fst))) measurable_const
  have h2 : Measurable fun p : (ℝ × (ℕ → Bool)) × ℝ ↦
      if p.2 = 1 / 2 then witnessNoise (p.1.2 1) else 0 :=
    Measurable.ite ((measurableSet_singleton (1 / 2)).preimage measurable_snd)
      ((Measurable.of_discrete (f := witnessNoise)).comp
        ((measurable_pi_apply 1).comp (measurable_snd.comp measurable_fst))) measurable_const
  have h1 : Measurable fun p : (ℝ × (ℕ → Bool)) × ℝ ↦
      if p.2 = 1 then p.1.1 • unbddE else 0 :=
    Measurable.ite ((measurableSet_singleton 1).preimage measurable_snd)
      ((measurable_fst.comp measurable_fst).smul_const _) measurable_const
  exact ((hphi.add h0).add h2).add h1

private lemma unbddY_integrable_and_mean (t : ℝ) :
    Integrable (fun q ↦ unbddY q t) unbddP_y ∧
      (∫ q, unbddY q t ∂unbddP_y) = unbddPhi witnessX0 t := by
  have hnoise_int (n : ℕ) :
      Integrable (fun q : ℝ × (ℕ → Bool) ↦ witnessNoise (q.2 n)) unbddP_y :=
    Integrable.of_bound ((Measurable.of_discrete (f := witnessNoise)).comp
      ((measurable_pi_apply n).comp measurable_snd)).aestronglyMeasurable (1 / 4)
      (ae_of_all _ fun _ ↦ (witnessNoise_norm _).le)
  have hnoise_mean (n : ℕ) :
      (∫ q : ℝ × (ℕ → Bool), witnessNoise (q.2 n) ∂unbddP_y) = 0 := by
    unfold unbddP_y; rw [integral_prod_symm _ (hnoise_int n)]
    simp [integral_witnessNoise n]
  by_cases ht0 : t = 0
  · subst ht0; simp_rw [unbddY_zero]
    refine ⟨(integrable_const _).add (hnoise_int 0), ?_⟩
    rw [integral_add (integrable_const _) (hnoise_int 0), integral_const, probReal_univ,
      one_smul, hnoise_mean 0, add_zero]
    simp [unbddPhi]
  · by_cases ht2 : t = 1 / 2
    · subst ht2; simp_rw [unbddY_half]
      refine ⟨hnoise_int 1, ?_⟩
      rw [hnoise_mean 1]
      simp [unbddPhi]
    · by_cases ht1 : t = 1
      · subst ht1; simp_rw [unbddY_one]
        have hid : Integrable id (gaussianReal 0 1) :=
          (memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable le_rfl
        have hq1_int : Integrable (fun q : ℝ × (ℕ → Bool) ↦ q.1) unbddP_y := by
          unfold unbddP_y
          exact (measurePreserving_fst (μ := gaussianReal 0 1) (ν := witnessP_y)).integrable_comp
            measurable_id.aestronglyMeasurable |>.mpr hid
        refine ⟨hq1_int.smul_const unbddE, ?_⟩
        rw [integral_smul_const]
        have hq1_mean : (∫ q : ℝ × (ℕ → Bool), q.1 ∂unbddP_y) = 0 := by
          unfold unbddP_y; rw [integral_prod _ hq1_int]
          simp [integral_id_gaussianReal]
        rw [hq1_mean, zero_smul]
        simp [unbddPhi]
      · simp_rw [unbddY_other _ ht0 ht2 ht1]
        exact ⟨integrable_const _, by rw [integral_const, probReal_univ, one_smul]⟩

private lemma unbddY_indepFun {t t' : ℝ} (hne : t ≠ t') :
    IndepFun (fun q ↦ unbddY q t) (fun q ↦ unbddY q t') unbddP_y := by
  have hiIndep : iIndepFun (fun n (ω₁ : ℕ → Bool) ↦ ω₁ n) witnessP_y := by
    unfold witnessP_y; exact iIndepFun_infinitePi (fun _ ↦ measurable_id)
  have h01 : (fun q : ℝ × (ℕ → Bool) ↦ q.2 0) ⟂ᵢ[unbddP_y] fun q ↦ q.2 1 := by
    unfold unbddP_y
    exact indepFun_snd (measurable_pi_apply 0) (measurable_pi_apply 1)
      (hiIndep.indepFun (by norm_num : (0 : ℕ) ≠ 1))
  have hfst0 : (fun q : ℝ × (ℕ → Bool) ↦ q.2 0) ⟂ᵢ[unbddP_y] fun q ↦ q.1 := by
    unfold unbddP_y; exact (indepFun_prod measurable_id (measurable_pi_apply 0)).symm
  have hfst1 : (fun q : ℝ × (ℕ → Bool) ↦ q.2 1) ⟂ᵢ[unbddP_y] fun q ↦ q.1 := by
    unfold unbddP_y; exact (indepFun_prod measurable_id (measurable_pi_apply 1)).symm
  have hm0 : Measurable (fun b : Bool ↦ witnessX0 + witnessNoise b) := Measurable.of_discrete
  have hm1 : Measurable witnessNoise := Measurable.of_discrete
  have hm2 : Measurable (fun x : ℝ ↦ x • unbddE) := measurable_id.smul_const unbddE
  by_cases ht0 : t = 0
  · subst ht0; simp_rw [unbddY_zero]
    by_cases ht'2 : t' = 1 / 2
    · subst ht'2; simp_rw [unbddY_half]; exact h01.comp hm0 hm1
    · by_cases ht'1 : t' = 1
      · subst ht'1; simp_rw [unbddY_one]; exact hfst0.comp hm0 hm2
      · simp_rw [unbddY_other _ hne.symm ht'2 ht'1]; exact indepFun_const_right _ _
  · by_cases ht2 : t = 1 / 2
    · subst ht2; simp_rw [unbddY_half]
      by_cases ht'0 : t' = 0
      · subst ht'0; simp_rw [unbddY_zero]; exact h01.symm.comp hm1 hm0
      · by_cases ht'1 : t' = 1
        · subst ht'1; simp_rw [unbddY_one]; exact hfst1.comp hm1 hm2
        · simp_rw [unbddY_other _ ht'0 hne.symm ht'1]; exact indepFun_const_right _ _
    · by_cases ht1 : t = 1
      · subst ht1; simp_rw [unbddY_one]
        by_cases ht'0 : t' = 0
        · subst ht'0; simp_rw [unbddY_zero]; exact hfst0.symm.comp hm2 hm0
        · by_cases ht'2 : t' = 1 / 2
          · subst ht'2; simp_rw [unbddY_half]; exact hfst1.symm.comp hm2 hm1
          · simp_rw [unbddY_other _ ht'0 ht'2 hne.symm]; exact indepFun_const_right _ _
      · simp_rw [unbddY_other _ ht0 ht2 ht1]; exact indepFun_const_left _ _

/-- Joint non-vacuity witness for Theorem 1 (`non_asymptotic_erm_bound`) demonstrating that $B_2$
only needs to bound `‖y q.1 (τ q.2)‖` $(P_y \times P_\tau)$-almost surely: here $B_2 = 1/4$ holds
everywhere at $\tau \equiv 1/2$, while `1 / 4 < ‖y q₀ 0‖` and $y(\cdot, t)$ is unbounded on
$[0, 1]$ away from $\mathrm{range}(\tau)$. -/
theorem exists_nonvacuous_thm1_witness_unbounded_off_tau :
    ∃ (P_y : Measure (ℝ × (ℕ → Bool))) (P_τ : Measure Unit),
      IsProbabilityMeasure P_y ∧ IsProbabilityMeasure P_τ ∧
      ∃ (y : (ℝ × (ℕ → Bool)) → ℝ → EuclideanSpace ℝ (Fin 2)) (τ : Unit → ℝ)
        (φ : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2))
        (x₀ : EuclideanSpace ℝ (Fin 2)) (B₂ : ℝ),
        0 ≤ B₂ ∧
        denaturationDataAssumption P_y 1 y φ x₀ ∧
        Measurable (Function.uncurry y) ∧
        (∀ q, y q 0 ∈ EuclideanSpace.unitCube 2) ∧
        (∀ᵐ p ∂(P_y.prod P_τ), ‖y p.1 (τ p.2)‖ ≤ B₂) ∧
        (∃ q₀, B₂ < ‖y q₀ 0‖) ∧
        (¬ ∃ B : ℝ, ∀ q t, t ∈ Icc (0 : ℝ) 1 → ‖y q t‖ ≤ B) ∧
        Measurable τ ∧
        (∀ ω₂, τ ω₂ ∈ Icc (0 : ℝ) 1) ∧
        (0 < ∫ q, ‖y q 0 - φ x₀ 0‖ ^ 2 ∂P_y) ∧
        (0 < denaturationGap P_τ φ τ x₀) ∧
        (0 < ∫ ω₂, (τ ω₂) ^ 2 ∂P_τ) ∧
        (∃ C > 0, ∀ {M N : ℕ}, 1 ≤ M → 1 ≤ N → ∀ {δ : ℝ}, 0 < δ → δ ≤ 1 →
          1 - 4 * δ ≤
            ((Measure.pi fun _ : Fin M ↦ P_y).prod
              (Measure.pi fun _ : Fin N ↦ P_τ)).real
              {p : (Fin M → ℝ × (ℕ → Bool)) × (Fin N → Unit) |
                ∀ fHat, IsEmpiricalRiskMinimizer 1
                  (fun j ↦ y (p.1 j) 0) (fun i ↦ τ (p.2 i))
                  (fun j i ↦ y (p.1 j) (τ (p.2 i))) fHat →
                ‖ermPrediction (fun j ↦ y (p.1 j) 0) fHat - x₀‖ ^ 2 ≤
                  C * (approximationError (P_y.prod P_τ) (fun q t ↦ y q.1 t)
                      (fun q ↦ τ q.2) 1 +
                    denaturationGap P_τ φ τ x₀ +
                    (1 : ℝ) ^ 2 * (∫ ω₂, (τ ω₂) ^ 2 ∂P_τ) +
                    (N : ℝ) ^ (-(1 / 2 : ℝ)) +
                    √((min (M : ℝ) (N : ℝ))⁻¹ * Real.log ((M : ℝ) / δ)))}) := by
  have hAssump : denaturationDataAssumption unbddP_y 1 unbddY unbddPhi witnessX0 := by
    rw [denaturationDataAssumption_def]
    exact ⟨fun t _ ↦ unbddY_integrable_and_mean t,
      fun x ↦ (continuous_unbddPhi x).continuousWithinAt,
      fun t _ t' _ hne ↦ unbddY_indepFun hne⟩
  have hy0 : ∀ q, unbddY q 0 ∈ EuclideanSpace.unitCube 2 := fun q ↦ by
    rw [unbddY_zero, ← witnessY_zero]; exact witnessY_zero_mem_unitCube q.2
  have hy_bdd : ∀ᵐ p ∂(unbddP_y.prod unbddP_τ),
      ‖unbddY p.1 (unbddTau p.2)‖ ≤ 1 / 4 := ae_of_all _ fun p ↦ by
    dsimp [unbddTau]; rw [unbddY_half, witnessNoise_norm]
  have hy0_gt : ∃ q₀, (1 / 4 : ℝ) < ‖unbddY q₀ 0‖ := ⟨(0, fun _ ↦ true), by
    have h0 : 3 / 4 = (unbddY (0, fun _ ↦ true) 0) 0 := by
      rw [unbddY_zero]; dsimp [witnessX0, witnessNoise, witnessE0]; norm_num
    have hle : |(unbddY (0, fun _ ↦ true) 0) 0| ≤ ‖unbddY (0, fun _ ↦ true) 0‖ :=
      (Real.norm_eq_abs _).symm.trans_le (PiLp.norm_apply_le _ 0)
    rw [← h0, abs_of_nonneg (by norm_num)] at hle; linarith⟩
  have hunbdd : ¬ ∃ B : ℝ, ∀ q t, t ∈ Icc (0 : ℝ) 1 → ‖unbddY q t‖ ≤ B := by
    rintro ⟨B, hB⟩
    have hle := hB (|B| + 1, fun _ ↦ true) 1 ⟨zero_le_one, le_rfl⟩
    rw [unbddY_one, norm_smul, Real.norm_of_nonneg (by positivity), unbddE_norm, mul_one] at hle
    linarith [le_abs_self B]
  have hnoise_pos : 0 < ∫ q, ‖unbddY q 0 - unbddPhi witnessX0 0‖ ^ 2 ∂unbddP_y := by
    have heq : (fun q : ℝ × (ℕ → Bool) ↦ ‖unbddY q 0 - unbddPhi witnessX0 0‖ ^ 2) =
        fun _ ↦ (1 / 4 : ℝ) ^ 2 := funext fun q ↦ by
      rw [unbddY_zero, show unbddPhi witnessX0 0 = witnessX0 by simp [unbddPhi],
        add_sub_cancel_left, witnessNoise_norm]
    rw [heq, integral_const, probReal_univ, one_smul]; norm_num
  have hgap_pos : 0 < denaturationGap unbddP_τ unbddPhi unbddTau witnessX0 := by
    rw [denaturationGap_def]
    have h0 : (∫ ω₂ : Unit, unbddPhi witnessX0 (unbddTau ω₂) ∂unbddP_τ) = 0 := by
      have heq : (fun ω₂ : Unit ↦ unbddPhi witnessX0 (unbddTau ω₂)) = 0 := funext fun _ ↦ by
        simp [unbddPhi, unbddTau]
      rw [heq]; simp
    rw [h0, zero_sub, norm_neg]
    have hne : witnessX0 ≠ 0 := fun h ↦ by
      have hc := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
      simp [witnessX0] at hc
    exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hne)
  have htau_pos : 0 < ∫ ω₂ : Unit, (unbddTau ω₂) ^ 2 ∂unbddP_τ := by
    have heq : (fun ω₂ : Unit ↦ (unbddTau ω₂) ^ 2) = fun _ ↦ (1 / 2 : ℝ) ^ 2 := rfl
    rw [heq, integral_const, probReal_univ, one_smul]; positivity
  have hbd := non_asymptotic_erm_bound unbddP_y unbddP_τ (L := 1) (B₂ := 1 / 4)
    one_pos (by norm_num) hAssump measurable_unbddY_uncurry hy0 Measurable.of_discrete
    (fun _ ↦ by norm_num [unbddTau]) hy_bdd
  exact ⟨unbddP_y, unbddP_τ, instIsProbabilityMeasureUnbddPy,
    instIsProbabilityMeasureUnbddPTau, unbddY, unbddTau, unbddPhi, witnessX0, 1 / 4,
    by norm_num, hAssump, measurable_unbddY_uncurry, hy0, hy_bdd, hy0_gt, hunbdd,
    Measurable.of_discrete, (fun _ ↦ by norm_num [unbddTau]),
    hnoise_pos, hgap_pos, htau_pos, hbd⟩

end NonVacuityWitness

end Papers.arxiv_2405_01124
