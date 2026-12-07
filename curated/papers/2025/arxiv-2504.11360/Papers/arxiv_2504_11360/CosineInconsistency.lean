module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicola Bariletto, Bernardo Flores, Stephen
   G. Walker, "Posterior Consistency in Parametric Models via a Tighter Notion of
   Identifiability", arXiv:2504.11360, https://arxiv.org/abs/2504.11360. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.OpenPos
public import Papers.arxiv_2504_11360.CosineModel

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Papers.arxiv_2504_11360.SequentialConsistency
import TauCeti.NumberTheory.DiophantineApproximation.SimultaneousExponent

/-!
# Full-Support Consistency at Positive Frequencies and Classical Regularity / MLE Failure

This module formalizes the positive-parameter posterior consistency corollary and the failure of
classical Walker regularity conditions and maximum likelihood estimation in the oscillatory cosine
density model `f_θ(x) = (1 + cos(θ x)) / (1 + sin θ / θ)` on `[0, 1]` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2504_11360.isInKLS_cosineDensity_of_isOpenPosMeasure`,
  `Papers.arxiv_2504_11360.isPosteriorConsistentAt_cosineDensity_of_pos`,
  `Papers.arxiv_2504_11360.isHellingerConsistentAt_cosineDensity_of_pos`,
  `Papers.arxiv_2504_11360.tendsto_posteriorPredictiveDensity_cosineDensity_of_pos`: Corollary 1
  establishing Kullback–Leibler support across `[0, ∞)` and parameter, Hellinger, and predictive
  posterior consistency at every `θ > 0` for any full-support probability prior on `[0, ∞)`
  (instantiated unconditionally on `Papers.arxiv_2504_11360.expCosinePrior`).
* `Papers.arxiv_2504_11360.isGreatest_image_Icc_cosineDensity`,
  `Papers.arxiv_2504_11360.sSup_image_Icc_cosineDensity`,
  `Papers.arxiv_2504_11360.tendsto_two_div_one_add_sinc_atTop`,
  `Papers.arxiv_2504_11360.infinite_nat_forall_sub_le_cosineDensity`,
  `Papers.arxiv_2504_11360.infinite_gt_pow_sampleLikelihood_cosineDensity`,
  `Papers.arxiv_2504_11360.two_pow_le_sSup_sampleLikelihood_cosineDensity`: simultaneous
  Diophantine peak alignment via Dirichlet's simultaneous approximation theorem, Remark 1 on the
  spatial maximum `2 / (1 + Real.sinc θ) → 2` and infinitely many likelihood peaks exceeding
  `(2 - δ)^n`, and the global sample-likelihood supremum lower bound `2^n`.
* `Papers.arxiv_2504_11360.zeroLocus_Icc_cosineDensity`,
  `Papers.arxiv_2504_11360.not_isWalkerW1_cosineDensity`,
  `Papers.arxiv_2504_11360.integral_mul_log_cosineDensity_lt_log_two`,
  `Papers.arxiv_2504_11360.integral_walkerW3_majorant_pos_cosineDensity`,
  `Papers.arxiv_2504_11360.not_isWalkerW3_cosineDensity`,
  `Papers.arxiv_2504_11360.proposition_failure_walker`: Proposition 2 proving that the cosine
  density model violates Walker's (1969) assumptions W1 and W3.
* `Papers.arxiv_2504_11360.integral_prod_cosineDensity_add_eq`,
  `Papers.arxiv_2504_11360.integral_prod_cosineDensity_add_le`,
  `Papers.arxiv_2504_11360.exists_const_lt_two_integral_prod_cosineDensity_add_le`: Lemma 2
  bounding `𝔼[∏ (f_θ(X_i) + ε)] ≤ (19 / 10 + ε)^n` uniformly across `θ, θ_star ∈ [0, ∞)`.
* `Papers.arxiv_2504_11360.exists_isGreatest_image_sampleLikelihood_cosineDensity`,
  `Papers.arxiv_2504_11360.ae_eventually_sSup_sampleLikelihood_lt_pow_cosineDensity`,
  `Papers.arxiv_2504_11360.ae_eventually_max_sampleLikelihood_lt_sSup_cosineDensity`,
  `Papers.arxiv_2504_11360.ae_forall_eventually_lt_of_isMaxOn_sampleLikelihood_cosineDensity`,
  `Papers.arxiv_2504_11360.ae_tendsto_atTop_of_isMaxOn_sampleLikelihood_cosineDensity`:
  Theorem 4 proving that `max_{θ ∈ [0, M]} ∏ f_θ(X_i) < sup_{θ ≥ 0} ∏ f_θ(X_i)` eventually almost
  surely under `F_{θ_star}^∞` for every `θ_star ≥ 0` and `M > 0`, so any maximum likelihood
  estimator diverges almost surely to `+∞` and is inconsistent at every `θ_star ≥ 0`.

## Source correspondence

* `arxiv.tex`:
  Section 5 (`Corollary 1`), Section 5.2, and Supplementary Material
  (`Proof of Proposition~\ref{pro:failure_walker}`,
  `Proof of Theorem~\ref{thm:MLE_inconsistency}`, `Remark 1`, and
  `\label{lem:upperbound_prod_likelihood}`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2504_11360

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

/-! ### 1. Corollary 1: Posterior consistency at all `θ > 0` under full-support priors -/

/-- Every parameter `θ ∈ [0, ∞)` lies in the Kullback–Leibler support `IsInKLS cosineDensity π₀`
whenever the prior `π₀` has full topological support on `CosineParam` (`π₀.IsOpenPosMeasure`). -/
theorem isInKLS_cosineDensity_of_isOpenPosMeasure {π₀ : Measure CosineParam}
    [π₀.IsOpenPosMeasure] (θ : CosineParam) :
    IsInKLS cosineDensity π₀ θ :=
  isInKLS_cosineDensity_of_forall_nhds_pos fun _ hA ↦ π₀.measure_pos_of_mem_nhds hA

/-- **Corollary 1 (parameter consistency)**: if a probability prior `π₀` has full support on
`[0, ∞)`, then the Bayesian posterior for `cosineDensity` is parameter-consistent at every
`θ > 0`. -/
theorem isPosteriorConsistentAt_cosineDensity_of_pos {π₀ : Measure CosineParam}
    [IsProbabilityMeasure π₀] [π₀.IsOpenPosMeasure] {θ : CosineParam} (hθ : 0 < (θ : ℝ)) :
    IsPosteriorConsistentAt cosineDensity π₀ θ :=
  (general_parametric_consistency isDensityModel_cosineDensity
    isMetricHellingerEquiv_cosineDensity (isInKLS_cosineDensity_of_isOpenPosMeasure θ)
    (isSeqIdentifiableAt_cosineDensity_of_pos hθ)).1

/-- **Corollary 1 (Hellinger posterior consistency)**: if a probability prior `π₀` has full
support on `[0, ∞)`, then the Bayesian posterior for `cosineDensity` is Hellinger-consistent at
every `θ > 0`. -/
theorem isHellingerConsistentAt_cosineDensity_of_pos {π₀ : Measure CosineParam}
    [IsProbabilityMeasure π₀] [π₀.IsOpenPosMeasure] {θ : CosineParam} (hθ : 0 < (θ : ℝ)) :
    IsHellingerConsistentAt cosineDensity π₀ θ :=
  (isDensityModel_cosineDensity.isPosteriorConsistentAt_iff_isHellingerConsistentAt π₀
    isMetricHellingerEquiv_cosineDensity θ).mp (isPosteriorConsistentAt_cosineDensity_of_pos hθ)

/-- **Corollary 1 (predictive density consistency)**: if a probability prior `π₀` has full support
on `[0, ∞)`, then at every `θ > 0` the posterior predictive density converges almost surely in
Hellinger distance to `cosineDensity θ`. -/
theorem tendsto_posteriorPredictiveDensity_cosineDensity_of_pos {π₀ : Measure CosineParam}
    [IsProbabilityMeasure π₀] [π₀.IsOpenPosMeasure] {θ : CosineParam} (hθ : 0 < (θ : ℝ)) :
    ∀ᵐ ω ∂(iidSampleMeasure cosineDensity θ),
      Tendsto (fun n ↦
        densityHellingerDist (posteriorPredictiveDensity cosineDensity π₀ n ω) (cosineDensity θ))
        atTop (𝓝 0) :=
  (general_parametric_consistency isDensityModel_cosineDensity
    isMetricHellingerEquiv_cosineDensity (isInKLS_cosineDensity_of_isOpenPosMeasure θ)
    (isSeqIdentifiableAt_cosineDensity_of_pos hθ)).2

/-- The standard unit-rate exponential prior `e^{-θ} dθ` on `CosineParam = [0, ∞)`, serving as a
concrete full-support probability measure on `[0, ∞)`. -/
noncomputable def expCosinePrior : Measure CosineParam :=
  (Measure.comap (Subtype.val : CosineParam → ℝ) volume).withDensity
    fun θ ↦ ENNReal.ofReal (Real.exp (-(θ : ℝ)))

/-- Definitional formula for `expCosinePrior`. -/
theorem expCosinePrior_def :
    expCosinePrior =
      (Measure.comap (Subtype.val : CosineParam → ℝ) volume).withDensity
        fun θ ↦ ENNReal.ofReal (Real.exp (-(θ : ℝ))) := by rfl

/-- `expCosinePrior` is a probability measure on `CosineParam`. -/
instance instIsProbabilityMeasureExpCosinePrior : IsProbabilityMeasure expCosinePrior := by
  refine ⟨?_⟩
  rw [expCosinePrior_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    lintegral_subtype_comap measurableSet_Ici (fun t : ℝ ↦ ENNReal.ofReal (Real.exp (-t))),
    setLIntegral_congr Ioi_ae_eq_Ici.symm,
    ← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_neg_Ioi 0)
      (ae_of_all _ fun _ ↦ Real.exp_nonneg _),
    integral_exp_neg_Ioi_zero, ENNReal.ofReal_one]

/-- `expCosinePrior` assigns strictly positive mass to every nonempty open subset of `[0, ∞)`. -/
instance instIsOpenPosMeasureExpCosinePrior : expCosinePrior.IsOpenPosMeasure := by
  refine ⟨fun U hU ⟨θ₀, hθ₀⟩ ↦ ?_⟩
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hU θ₀ hθ₀
  set m : Measure CosineParam := Measure.comap (Subtype.val : CosineParam → ℝ) volume
  let J : Set CosineParam := Subtype.val ⁻¹' Set.Icc (θ₀ : ℝ) ((θ₀ : ℝ) + r / 2)
  have hJ_sub : J ⊆ U := fun θ ⟨hlo, hhi⟩ ↦ hr_sub (by
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_of_nonneg (by linarith)]; linarith)
  have hvol_J : m J = ENNReal.ofReal (r / 2) := by
    rw [(MeasurableEmbedding.subtype_coe measurableSet_Ici).comap_apply]
    have himg : Subtype.val '' J = Set.Icc (θ₀ : ℝ) ((θ₀ : ℝ) + r / 2) := by
      ext t; exact ⟨by rintro ⟨_, hθ, rfl⟩; exact hθ, fun ht ↦ ⟨⟨t, θ₀.2.trans ht.1⟩, ht, rfl⟩⟩
    rw [himg, Real.volume_Icc, add_sub_cancel_left]
  set c : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-((θ₀ : ℝ) + r / 2)))
  have hpos : 0 < c * m J := by
    rw [hvol_J]
    exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
      (ENNReal.ofReal_pos.mpr (half_pos hr_pos)).ne'
  rw [expCosinePrior_def, withDensity_apply _ hU.measurableSet]
  refine (hpos.trans_le ?_).ne'
  calc c * m J = ∫⁻ _ in J, c ∂m := (setLIntegral_const J c).symm
    _ ≤ ∫⁻ θ in J, ENNReal.ofReal (Real.exp (-(θ : ℝ))) ∂m :=
        setLIntegral_mono (measurable_subtype_coe.neg.exp.ennreal_ofReal) fun θ hθ ↦
          ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (neg_le_neg hθ.2))
    _ ≤ ∫⁻ θ in U, ENNReal.ofReal (Real.exp (-(θ : ℝ))) ∂m := lintegral_mono_set hJ_sub

/-- Concrete unconditional instantiation of Corollary 1 for `expCosinePrior` at every `θ > 0`. -/
theorem isPosteriorConsistentAt_cosineDensity_expCosinePrior {θ : CosineParam}
    (hθ : 0 < (θ : ℝ)) :
    IsPosteriorConsistentAt cosineDensity expCosinePrior θ :=
  isPosteriorConsistentAt_cosineDensity_of_pos hθ

/-! ### 2. Simultaneous Diophantine peak alignment, Remark 1, and global likelihood supremum -/

private lemma one_add_sinc_pos {t : ℝ} (ht : 0 ≤ t) : 0 < 1 + Real.sinc t := by
  linarith [two_thirds_le_one_add_sinc ht]

private lemma abs_sinc_le_inv_of_pos {t : ℝ} (ht : 0 < t) : |Real.sinc t| ≤ t⁻¹ := by
  rw [Real.sinc_of_ne_zero ht.ne', abs_div, abs_of_pos ht, div_le_iff₀ ht, inv_mul_cancel₀ ht.ne']
  exact Real.abs_sin_le_one t

private lemma tendsto_sinc_atTop : Tendsto Real.sinc atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ tendsto_inv_atTop_zero
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  simpa [Real.norm_eq_abs] using abs_sinc_le_inv_of_pos ht

/-- **Remark 1 (spatial maximum attainment)**: on `[0, 1]`, `cosineDensity θ` attains its maximum
value `2 / (1 + Real.sinc θ)` at `x = 0`. -/
theorem isGreatest_image_Icc_cosineDensity (θ : CosineParam) :
    IsGreatest (cosineDensity θ '' Set.Icc (0 : ℝ) 1) (2 / (1 + Real.sinc (θ : ℝ))) := by
  refine ⟨⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩, ?_⟩
  · rw [cosineDensity_of_mem_Icc ⟨le_rfl, zero_le_one⟩]; norm_num
  · rintro _ ⟨x, hx, rfl⟩
    rw [cosineDensity_of_mem_Icc hx]
    exact div_le_div_of_nonneg_right (by linarith [Real.cos_le_one ((θ : ℝ) * x)])
      (one_add_sinc_pos θ.2).le

/-- **Remark 1 (spatial supremum formula)**: `sup_{x ∈ [0, 1]} f_θ(x) = 2 / (1 + Real.sinc θ)`. -/
theorem sSup_image_Icc_cosineDensity (θ : CosineParam) :
    sSup (cosineDensity θ '' Set.Icc (0 : ℝ) 1) = 2 / (1 + Real.sinc (θ : ℝ)) :=
  (isGreatest_image_Icc_cosineDensity θ).csSup_eq

/-- **Remark 1 (asymptotic spatial peak height)**: as `t → ∞`, the spatial maximum
`2 / (1 + Real.sinc t)` of `cosineDensity` on `[0, 1]` converges to `2`. -/
theorem tendsto_two_div_one_add_sinc_atTop :
    Tendsto (fun t : ℝ ↦ 2 / (1 + Real.sinc t)) atTop (𝓝 2) := by
  have hd : Tendsto (fun t : ℝ ↦ 1 + Real.sinc t) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add tendsto_sinc_atTop
  convert (tendsto_const_nhds (x := (2 : ℝ))).div hd one_ne_zero using 1
  norm_num

/-- **Simultaneous Diophantine peak alignment (Step 1 of Theorem 4)**: for any sample size `n`,
sample coordinates `ω 0, ..., ω (n - 1) ∈ [0, 1]`, threshold `M : ℝ`, and `δ > 0`, there exist
infinitely many natural numbers `q > M` at which `f_q(ω i) ≥ 2 - δ` simultaneously for all
`i ∈ Finset.range n`. -/
theorem infinite_nat_forall_sub_le_cosineDensity (n : ℕ) {ω : ℕ → ℝ}
    (hω : ∀ i ∈ Finset.range n, ω i ∈ Set.Icc (0 : ℝ) 1) (M : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    {q : ℕ | M < (q : ℝ) ∧ ∀ i ∈ Finset.range n,
      2 - δ ≤ cosineDensity ⟨(q : ℝ), Nat.cast_nonneg q⟩ (ω i)}.Infinite := by
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · refine (Set.Ioi_infinite (Nat.floor (max M 0))).mono fun q hq ↦ ⟨?_, fun _ hi ↦ by simp at hi⟩
    exact (le_max_left M 0).trans_lt ((Nat.lt_floor_add_one (max M 0)).trans_le
      (by exact_mod_cast Nat.succ_le_of_lt hq))
  · set η : ℝ := min δ 1
    have hη_pos : 0 < η := lt_min hδ zero_lt_one
    have hsqrt_pos : 0 < √η := Real.sqrt_pos.mpr hη_pos
    let α : Fin n → ℝ := fun j ↦ ω j / (2 * π)
    have hS_inf := TauCeti.infinite_simultaneousApproximationDenominators_inv_card α
    set R : ℝ := max M (max (4 / η) ((2 * π / √η) ^ n))
    refine (hS_inf.sdiff (Set.finite_lt_nat (Nat.floor (max R 0) + 1))).mono ?_
    rintro q ⟨hqS, hqN⟩
    have hR0_lt : max R 0 < (q : ℝ) :=
      (Nat.lt_floor_add_one (max R 0)).trans_le (by exact_mod_cast not_lt.mp hqN)
    have hR_lt : R < (q : ℝ) := (le_max_left R 0).trans_lt hR0_lt
    have hq_pos : 0 < (q : ℝ) := (le_max_right R 0).trans_lt hR0_lt
    have h4η_lt : 4 / η < (q : ℝ) := ((le_max_left _ _).trans (le_max_right M _)).trans_lt hR_lt
    have hpow_lt : (2 * π / √η) ^ n < (q : ℝ) :=
      ((le_max_right _ _).trans (le_max_right M _)).trans_lt hR_lt
    rw [Fintype.card_fin] at hqS
    obtain ⟨_, p, hp⟩ := TauCeti.mem_simultaneousApproximationDenominators.mp hqS
    have hden_ub : 1 + Real.sinc (q : ℝ) ≤ 1 + η / 4 := by
      have hinv : (q : ℝ)⁻¹ ≤ η / 4 := by
        rw [inv_le_comm₀ hq_pos (by positivity), inv_div]; exact h4η_lt.le
      linarith [(abs_le.mp (abs_sinc_le_inv_of_pos hq_pos)).2]
    have hu_le : 2 * π * (q : ℝ) ^ (-(n : ℝ)⁻¹) ≤ √η := by
      have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
      have hpow_q : ((q : ℝ) ^ (-(n : ℝ)⁻¹)) ^ n = (q : ℝ)⁻¹ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hq_pos.le, neg_mul, inv_mul_cancel₀ hn_ne,
          Real.rpow_neg_one]
      refine le_of_pow_le_pow_left₀ hn_pos.ne' hsqrt_pos.le ?_
      rw [mul_pow, hpow_q, ← div_eq_mul_inv, div_le_iff₀ hq_pos]
      have hdiv := hpow_lt.le
      rwa [div_pow, div_le_iff₀ (pow_pos hsqrt_pos n), mul_comm (q : ℝ)] at hdiv
    refine ⟨(le_max_left M _).trans_lt hR_lt, fun i hi ↦ ?_⟩
    let j : Fin n := ⟨i, Finset.mem_range.mp hi⟩
    set φ : ℝ := (q : ℝ) * ω i - (p j : ℝ) * (2 * π)
    have hφ_abs : |φ| ≤ √η := by
      have hmul := mul_le_mul_of_nonneg_left (hp j) (by positivity : 0 ≤ 2 * π)
      have hrew : 2 * π * |(q : ℝ) * α j - (p j : ℝ)| = |φ| := by
        rw [← abs_of_pos (by positivity : 0 < 2 * π), ← abs_mul]
        congr 1; dsimp [α, j, φ]; field_simp [Real.pi_pos.ne']
      exact (hrew ▸ hmul).trans hu_le
    have hφ_sq : φ ^ 2 ≤ η := by
      simpa [sq_abs, Real.sq_sqrt hη_pos.le] using pow_le_pow_left₀ (abs_nonneg φ) hφ_abs 2
    have hcos_lb : 1 - η / 2 ≤ Real.cos ((q : ℝ) * ω i) := by
      rw [show (q : ℝ) * ω i = φ + (p j : ℝ) * (2 * π) by dsimp [φ]; ring,
        Real.cos_add_int_mul_two_pi]
      linarith [Real.one_sub_sq_div_two_le_cos (x := φ)]
    have hden_pos : 0 < 1 + Real.sinc (q : ℝ) := one_add_sinc_pos hq_pos.le
    rw [cosineDensity_of_mem_Icc (hω i hi), le_div_iff₀ hden_pos]
    calc (2 - δ) * (1 + Real.sinc (q : ℝ))
        ≤ (2 - η) * (1 + Real.sinc (q : ℝ)) :=
          mul_le_mul_of_nonneg_right (by linarith [min_le_left δ 1]) hden_pos.le
      _ ≤ (2 - η) * (1 + η / 4) :=
          mul_le_mul_of_nonneg_left hden_ub (by linarith [min_le_right δ 1])
      _ ≤ 2 - η / 2 := by nlinarith [sq_nonneg η]
      _ ≤ 1 + Real.cos ((q : ℝ) * ω i) := by linarith

/-- **Remark 1 (infinitely many sample-likelihood peaks above any threshold)**: for any `n ≥ 1`,
`ω 0, ..., ω (n - 1) ∈ [0, 1]`, `M : ℝ`, and `δ ∈ (0, 2)`, there exist infinitely many parameters
`θ > M` where the product likelihood strictly exceeds `(2 - δ)^n`. -/
theorem infinite_gt_pow_sampleLikelihood_cosineDensity {n : ℕ} (hn : 1 ≤ n) {ω : ℕ → ℝ}
    (hω : ∀ i ∈ Finset.range n, ω i ∈ Set.Icc (0 : ℝ) 1) (M : ℝ) {δ : ℝ}
    (hδ : δ ∈ Set.Ioo (0 : ℝ) 2) :
    {θ : CosineParam |
      M < (θ : ℝ) ∧ (2 - δ) ^ n < sampleLikelihood cosineDensity n ω θ}.Infinite := by
  have hnat := infinite_nat_forall_sub_le_cosineDensity n hω M (half_pos hδ.1)
  let emb : ℕ → CosineParam := fun q ↦ ⟨(q : ℝ), Nat.cast_nonneg q⟩
  have hinj : Function.Injective emb := fun a b hab ↦ Nat.cast_inj.mp (Subtype.ext_iff.mp hab)
  refine (hnat.image hinj.injOn).mono ?_
  rintro _ ⟨q, ⟨hqM, hq_dens⟩, rfl⟩
  have hlt_pow : (2 - δ) ^ n < (2 - δ / 2) ^ n :=
    pow_lt_pow_left₀ (by linarith [hδ.1]) (by linarith [hδ.2]) (Nat.one_le_iff_ne_zero.mp hn)
  refine ⟨hqM, hlt_pow.trans_le ?_⟩
  rw [sampleLikelihood_apply]
  calc (2 - δ / 2) ^ n = ∏ _ ∈ Finset.range n, (2 - δ / 2) := by simp
    _ ≤ ∏ i ∈ Finset.range n, cosineDensity (emb q) (ω i) :=
        Finset.prod_le_prod₀ (fun _ _ ↦ by linarith [hδ.2]) hq_dens

/-- Uniform upper bound `sampleLikelihood cosineDensity n ω θ ≤ 3^n` across all `θ ∈ [0, ∞)`. -/
theorem sampleLikelihood_cosineDensity_le_three_pow (n : ℕ) (ω : ℕ → ℝ) (θ : CosineParam) :
    sampleLikelihood cosineDensity n ω θ ≤ 3 ^ n := by
  rw [sampleLikelihood_apply]
  exact (Finset.prod_le_prod₀ (g := fun _ ↦ (3 : ℝ)) (fun i _ ↦ cosineDensity_nonneg θ (ω i))
    fun i _ ↦ cosineDensity_le_three θ (ω i)).trans_eq (by simp)

/-- The range of `sampleLikelihood cosineDensity n ω` on `CosineParam` is bounded above. -/
theorem bddAbove_range_sampleLikelihood_cosineDensity (n : ℕ) (ω : ℕ → ℝ) :
    BddAbove (Set.range (sampleLikelihood cosineDensity n ω)) :=
  ⟨3 ^ n, by rintro _ ⟨θ, rfl⟩; exact sampleLikelihood_cosineDensity_le_three_pow n ω θ⟩

/-- **Step 1 global likelihood supremum lower bound**: for any `ω 0, ..., ω (n - 1) ∈ [0, 1]`,
`2^n ≤ sup_{θ ≥ 0} ∏_{i=0}^{n-1} f_θ(ω_i)`. -/
theorem two_pow_le_sSup_sampleLikelihood_cosineDensity {n : ℕ} {ω : ℕ → ℝ}
    (hω : ∀ i ∈ Finset.range n, ω i ∈ Set.Icc (0 : ℝ) 1) :
    2 ^ n ≤ sSup (Set.range (sampleLikelihood cosineDensity n ω)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · simpa using le_csSup (bddAbove_range_sampleLikelihood_cosineDensity 0 ω)
      ⟨⟨0, le_rfl⟩, by simp [sampleLikelihood_apply]⟩
  · have hlim : Tendsto (fun k : ℕ ↦ (2 - 1 / ((k : ℝ) + 1)) ^ n) atTop (𝓝 (2 ^ n)) := by
      simpa using ((tendsto_const_nhds (x := (2 : ℝ))).sub
        tendsto_one_div_add_atTop_nhds_zero_nat).pow n
    refine le_of_tendsto hlim (Eventually.of_forall fun k ↦ ?_)
    have hδk : 1 / ((k : ℝ) + 1) ∈ Set.Ioo (0 : ℝ) 2 :=
      ⟨by positivity, by rw [div_lt_iff₀ (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) k]⟩
    obtain ⟨θ, _, hθ⟩ :=
      (infinite_gt_pow_sampleLikelihood_cosineDensity hn_pos hω 0 hδk).nonempty
    exact hθ.le.trans (le_csSup (bddAbove_range_sampleLikelihood_cosineDensity n ω) ⟨θ, rfl⟩)

/-- **Step 1 MLE lower bound**: if `θ_hat` globally maximizes `sampleLikelihood cosineDensity n ω`
on `[0, ∞)` for observations `ω 0, ..., ω (n - 1) ∈ [0, 1]`, then
`2^n ≤ sampleLikelihood cosineDensity n ω θ_hat`. -/
theorem two_pow_le_of_isMaxOn_sampleLikelihood_cosineDensity {n : ℕ} {ω : ℕ → ℝ}
    (hω : ∀ i ∈ Finset.range n, ω i ∈ Set.Icc (0 : ℝ) 1) {θ_hat : CosineParam}
    (hmle : IsMaxOn (sampleLikelihood cosineDensity n ω) Set.univ θ_hat) :
    2 ^ n ≤ sampleLikelihood cosineDensity n ω θ_hat :=
  (two_pow_le_sSup_sampleLikelihood_cosineDensity hω).trans
    (csSup_le (Set.range_nonempty _) (by rintro _ ⟨θ, rfl⟩; exact hmle trivial))

/-! ### 3. Proposition 2: Failure of Walker's classical assumptions W1 and W3 -/

/-- Exact zero-locus formula for `cosineDensity θ` on `[0, 1]`:
`{x ∈ [0, 1] | f_θ(x) = 0} = {x ∈ [0, 1] | ∃ k : ℕ, θ x = (2k + 1)π}`. -/
theorem zeroLocus_Icc_cosineDensity (θ : CosineParam) :
    {x : ℝ | x ∈ Set.Icc (0 : ℝ) 1 ∧ cosineDensity θ x = 0} =
      {x : ℝ | x ∈ Set.Icc (0 : ℝ) 1 ∧ ∃ k : ℕ, (θ : ℝ) * x = (2 * (k : ℝ) + 1) * π} := by
  ext x; simp only [Set.mem_ofPred_eq]; refine and_congr_right fun hx ↦ ?_
  rw [cosineDensity_of_mem_Icc hx, div_eq_zero_iff, or_iff_left (one_add_sinc_pos θ.2).ne']
  constructor
  · intro hcos
    obtain ⟨m, hm⟩ := (Real.cos_eq_one_iff ((θ : ℝ) * x - π)).mp
      (by rw [Real.cos_sub_pi]; linarith)
    have h2m1_nn : 0 ≤ (2 * (m : ℝ) + 1) * π := by linarith [mul_nonneg θ.2 hx.1]
    have hm_nn : 0 ≤ m := by
      have h1 : 0 ≤ 2 * (m : ℝ) + 1 := nonneg_of_mul_nonneg_left h2m1_nn Real.pi_pos
      have h2 : (-1 : ℤ) ≤ 2 * m := by exact_mod_cast (by linarith : (-1 : ℝ) ≤ 2 * (m : ℝ))
      omega
    have hm_cast : ((m.toNat : ℕ) : ℝ) = (m : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hm_nn
    exact ⟨m.toNat, by rw [hm_cast]; linarith⟩
  · rintro ⟨k, hk⟩
    rw [hk, show (2 * (k : ℝ) + 1) * π = π + ((k : ℤ) : ℝ) * (2 * π) by push_cast; ring,
      Real.cos_add_int_mul_two_pi, Real.cos_pi]
    ring

/-- **Proposition 2 (part 1)**: the oscillatory cosine density model fails Walker's support
invariance condition `IsWalkerW1`. -/
theorem not_isWalkerW1_cosineDensity : ¬ IsWalkerW1 cosineDensity := by
  rw [isWalkerW1_iff]; intro hw1
  let θ₀ : CosineParam := ⟨0, le_rfl⟩
  let θ₁ : CosineParam := ⟨2 * π, mul_nonneg zero_le_two Real.pi_pos.le⟩
  have hx : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
  have hmem : (1 / 2 : ℝ) ∈ {x : ℝ | cosineDensity θ₁ x = 0} := by
    have hz : (1 / 2 : ℝ) ∈ {x : ℝ | x ∈ Set.Icc (0 : ℝ) 1 ∧ cosineDensity θ₁ x = 0} := by
      rw [zeroLocus_Icc_cosineDensity]; exact ⟨hx, 0, by dsimp [θ₁]; ring⟩
    exact hz.2
  rw [← hw1 θ₀ θ₁, Set.mem_ofPred_eq, cosineDensity_zero_apply, Set.indicator_of_mem hx] at hmem
  norm_num at hmem

private lemma abs_mul_log_le_six_of_mem_Icc {u : ℝ} (hu0 : 0 ≤ u) (hu3 : u ≤ 3) :
    |u * Real.log u| ≤ 6 := by
  rcases hu0.eq_or_lt with rfl | hu_pos
  · simp
  · rcases lt_or_ge u 1 with hu1 | hu1
    · rw [abs_mul, abs_of_pos hu_pos, abs_of_neg (Real.log_neg hu_pos hu1)]
      have hsqrt_pos : 0 < √u := Real.sqrt_pos.mpr hu_pos
      have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr hsqrt_pos)
      rw [Real.log_inv, Real.log_sqrt hu0] at hinv
      have hmul := mul_le_mul_of_nonneg_left (by linarith : -Real.log u ≤ 2 * (√u)⁻¹) hu0
      have hcancel : u * (2 * (√u)⁻¹) = 2 * √u := by
        have hsq : √u * √u = u := Real.mul_self_sqrt hu0
        field_simp [hsqrt_pos.ne']; linarith
      have hsqrt_le : √u ≤ 1 := by simpa using Real.sqrt_le_sqrt hu1.le
      linarith
    · have hlog_nn : 0 ≤ Real.log u := Real.log_nonneg hu1
      have hlog_le : Real.log u ≤ 2 := (Real.log_le_sub_one_of_pos hu_pos).trans (by linarith)
      rw [abs_of_nonneg (mul_nonneg hu0 hlog_nn)]; nlinarith

/-- Lebesgue integrability of `x ↦ f_{θ_star}(x) log f_{θ_star}(x)` for every
`θ_star ∈ [0, ∞)`. -/
theorem integrable_mul_log_cosineDensity (θ_star : CosineParam) :
    Integrable (fun x ↦ cosineDensity θ_star x * Real.log (cosineDensity θ_star x)) volume := by
  have hf := isLebesgueDensity_cosineDensity θ_star
  have hdom : Integrable ((Set.Icc (0 : ℝ) 1).indicator fun _ ↦ (6 : ℝ)) volume :=
    (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const (hs := by simp))
  refine hdom.mono' (hf.measurable.mul hf.measurable.log).aestronglyMeasurable
    (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs]
  by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
  · rw [Set.indicator_of_mem hx]
    exact abs_mul_log_le_six_of_mem_Icc (cosineDensity_nonneg θ_star x)
      (cosineDensity_le_three θ_star x)
  · simp [cosineDensity_of_notMem_Icc hx, hx]

/-- Differential-entropy upper bound `∫ f_{θ_star}(x) log f_{θ_star}(x) dx < log 2` valid for
every `θ_star ∈ [0, ∞)`. -/
theorem integral_mul_log_cosineDensity_lt_log_two (θ_star : CosineParam) :
    ∫ x, cosineDensity θ_star x * Real.log (cosineDensity θ_star x) < Real.log 2 := by
  have hf := isLebesgueDensity_cosineDensity θ_star
  have hint_sq : Integrable (fun x ↦ cosineDensity θ_star x ^ 2) volume := by
    refine (hf.integrable.const_mul 3).mono' (hf.measurable.pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    nlinarith [cosineDensity_nonneg θ_star x, cosineDensity_le_three θ_star x]
  have hint1 : Integrable
      (fun x ↦ cosineDensity θ_star x * Real.log (cosineDensity θ_star x) -
        cosineDensity θ_star x * Real.log 2) volume :=
    (integrable_mul_log_cosineDensity θ_star).sub (hf.integrable.mul_const (Real.log 2))
  have hint2 : Integrable
      (fun x ↦ 1 / 2 * cosineDensity θ_star x ^ 2 - cosineDensity θ_star x) volume :=
    (hint_sq.const_mul (1 / 2)).sub hf.integrable
  have hint_le := integral_mono hint1 hint2 fun x ↦ by
    rcases (cosineDensity_nonneg θ_star x).eq_or_lt with h0 | hpos
    · simp [← h0]
    · dsimp only
      rw [← mul_sub, ← Real.log_div hpos.ne' two_ne_zero]
      nlinarith [mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (half_pos hpos)) hpos.le]
  rw [integral_sub (integrable_mul_log_cosineDensity θ_star)
      (hf.integrable.mul_const (Real.log 2)),
    integral_mul_const, hf.integral_eq_one, one_mul,
    integral_sub (hint_sq.const_mul (1 / 2)) hf.integrable,
    integral_const_mul, hf.integral_eq_one] at hint_le
  linarith [integral_sq_cosineDensity_le θ_star]

/-- The parameter space `[0, ∞)` is unbounded in `ℝ`. -/
theorem not_isBounded_Ici_zero : ¬ Bornology.IsBounded (Set.Ici (0 : ℝ)) := by
  intro hbdd
  obtain ⟨r, hr⟩ := hbdd.subset_closedBall 0
  set t : ℝ := max r 0 + 1
  have ht_mem : t ∈ Metric.closedBall (0 : ℝ) r := hr (show 0 ≤ t by dsimp [t]; positivity)
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_nonneg (by dsimp [t]; positivity)]
    at ht_mem
  dsimp [t] at ht_mem; linarith [le_max_left r 0]

/-- Any integrable tail log-likelihood majorant `K` satisfying
`log f_θ(x) - log f_{θ_star}(x) < K(x)` for all `θ > M` has strictly positive expectation
`0 < ∫ K(x) f_{θ_star}(x) dx` at every `θ_star ∈ [0, ∞)` and `M : ℝ`. -/
theorem integral_walkerW3_majorant_pos_cosineDensity (θ_star : CosineParam) (M : ℝ) {K : ℝ → ℝ}
    (hint : Integrable (fun x ↦ K x * cosineDensity θ_star x) volume)
    (hK : ∀ θ : CosineParam, M < (θ : ℝ) → ∀ x : ℝ,
      0 < cosineDensity θ_star x → 0 < cosineDensity θ x →
      Real.log (cosineDensity θ x) - Real.log (cosineDensity θ_star x) < K x) :
    0 < ∫ x, K x * cosineDensity θ_star x := by
  have hf := isLebesgueDensity_cosineDensity θ_star
  have hK_lb : ∀ x : ℝ, 0 < cosineDensity θ_star x →
      Real.log 2 - Real.log (cosineDensity θ_star x) ≤ K x := fun x hfx ↦ by
    have hx_Icc : x ∈ Set.Icc (0 : ℝ) 1 := by
      by_contra hnot; rw [cosineDensity_of_notMem_Icc hnot] at hfx; exact lt_irrefl 0 hfx
    have h1 : Tendsto (fun k : ℕ ↦ 2 - 1 / ((k : ℝ) + 1)) atTop (𝓝 2) := by
      simpa using (tendsto_const_nhds (x := (2 : ℝ))).sub tendsto_one_div_add_atTop_nhds_zero_nat
    refine le_of_tendsto (((Real.continuousAt_log two_ne_zero).tendsto.comp h1).sub
      tendsto_const_nhds) (Eventually.of_forall fun k ↦ ?_)
    have hδ_le1 : 1 / ((k : ℝ) + 1) ≤ 1 :=
      div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by positivity)
    obtain ⟨q, hqM, hq_dens⟩ := (infinite_nat_forall_sub_le_cosineDensity 1
      (ω := fun _ ↦ x) (fun _ _ ↦ hx_Icc) M (by positivity : 0 < 1 / ((k : ℝ) + 1))).nonempty
    let θ_q : CosineParam := ⟨(q : ℝ), Nat.cast_nonneg q⟩
    have hqx : 2 - 1 / ((k : ℝ) + 1) ≤ cosineDensity θ_q x :=
      hq_dens 0 (Finset.mem_range.mpr zero_lt_one)
    have h2_pos : 0 < 2 - 1 / ((k : ℝ) + 1) := by linarith
    exact (sub_le_sub_right (Real.log_le_log h2_pos hqx) _).trans
      (hK θ_q hqM x hfx (h2_pos.trans_le hqx)).le
  have hint1 : Integrable
      (fun x ↦ cosineDensity θ_star x * Real.log 2 -
        cosineDensity θ_star x * Real.log (cosineDensity θ_star x)) volume :=
    (hf.integrable.mul_const (Real.log 2)).sub (integrable_mul_log_cosineDensity θ_star)
  have hint_le := integral_mono hint1 hint fun x ↦ by
    rcases (cosineDensity_nonneg θ_star x).eq_or_lt with h0 | hpos
    · simp [← h0]
    · dsimp only; nlinarith [mul_le_mul_of_nonneg_right (hK_lb x hpos) hpos.le]
  rw [integral_sub (hf.integrable.mul_const (Real.log 2))
      (integrable_mul_log_cosineDensity θ_star),
    integral_mul_const, hf.integral_eq_one, one_mul] at hint_le
  linarith [integral_mul_log_cosineDensity_lt_log_two θ_star]

/-- **Proposition 2 (part 2)**: the oscillatory cosine density model fails Walker's tail decay
condition `IsWalkerW3` on `[0, ∞)`. -/
theorem not_isWalkerW3_cosineDensity : ¬ IsWalkerW3 (Set.Ici (0 : ℝ)) cosineDensity := by
  rw [isWalkerW3_iff]; intro hw3
  obtain ⟨M₀, K, _, hKM, L, hL_neg, hL_lim⟩ := hw3 not_isBounded_Ici_zero ⟨0, le_rfl⟩
  have hev : ∀ᶠ M : ℝ in atTop, 0 ≤ ∫ x, K M x * cosineDensity ⟨0, le_rfl⟩ x := by
    filter_upwards [eventually_ge_atTop M₀] with M hM
    obtain ⟨hint, hK⟩ := hKM M hM
    exact (integral_walkerW3_majorant_pos_cosineDensity ⟨0, le_rfl⟩ M hint
      fun θ hθ ↦ hK θ (by rwa [abs_of_nonneg θ.2])).le
  linarith [ge_of_tendsto hL_lim hev]

/-- **Proposition 2**: the oscillatory cosine density family fails both Walker assumptions W1 and
W3 on `[0, ∞)`. -/
theorem proposition_failure_walker :
    ¬ IsWalkerW1 cosineDensity ∧ ¬ IsWalkerW3 (Set.Ici (0 : ℝ)) cosineDensity :=
  ⟨not_isWalkerW1_cosineDensity, not_isWalkerW3_cosineDensity⟩

/-! ### 4. Lemma 2: Uniform expectation bound for shifted likelihood products -/

/-- Exact i.i.d. expectation identity
`𝔼_{θ_star}[∏_{i=0}^{n-1} (f_θ(X_i) + ε)] = (∫ f_θ(x) f_{θ_star}(x) dx + ε)^n`. -/
theorem integral_prod_cosineDensity_add_eq (θ_star θ : CosineParam) (n : ℕ) (ε : ℝ) :
    ∫ ω, (∏ i ∈ Finset.range n, (cosineDensity θ (ω i) + ε))
      ∂(iidSampleMeasure cosineDensity θ_star) =
      ((∫ x, cosineDensity θ x * cosineDensity θ_star x) + ε) ^ n := by
  have hg₀ := isLebesgueDensity_cosineDensity θ_star
  have hgθ := isLebesgueDensity_cosineDensity θ
  let G : Measure ℝ := densityMeasure (cosineDensity θ_star)
  let _ : IsProbabilityMeasure G := hg₀.isProbabilityMeasure_densityMeasure
  let _ : SigmaFinite G := inferInstance
  let _ : ∀ _ : ℕ, IsProbabilityMeasure G := fun _ ↦ inferInstance
  let I : Finset ℕ := Finset.range n
  let _ : ∀ _ : I, SigmaFinite G := fun _ ↦ inferInstance
  let φ : ℝ → ℝ := fun x ↦ cosineDensity θ x + ε
  have hφ_int : Integrable φ G :=
    Integrable.of_bound (hgθ.measurable.add measurable_const).aestronglyMeasurable (3 + |ε|)
      (ae_of_all _ fun x ↦ by
        refine (norm_add_le (cosineDensity θ x) ε).trans
          (add_le_add ?_ (by rw [Real.norm_eq_abs]))
        rw [Real.norm_of_nonneg (cosineDensity_nonneg θ x)]; exact cosineDensity_le_three θ x)
  let P_fin : (∀ _ : I, ℝ) → ℝ := fun y ↦ ∏ i : I, φ (y i)
  have hP_int : Integrable P_fin (Measure.pi fun _ : I ↦ G) :=
    Integrable.fintype_prod fun _ ↦ hφ_int
  have hmap : (iidSampleMeasure cosineDensity θ_star).map I.restrict =
      Measure.pi (fun _ : I ↦ G) := by
    rw [iidSampleMeasure_def]; exact Measure.infinitePi_map_restrict (fun _ : ℕ ↦ G)
  have hcongr : (fun ω : ℕ → ℝ ↦ ∏ i ∈ Finset.range n, φ (ω i)) =
      fun ω ↦ P_fin (I.restrict ω) :=
    funext fun ω ↦ (Finset.prod_attach I (fun j ↦ φ (ω j))).symm
  change ∫ ω, (∏ i ∈ Finset.range n, φ (ω i)) ∂(iidSampleMeasure cosineDensity θ_star) = _
  rw [hcongr, ← integral_map (Finset.measurable_restrict I).aemeasurable
      (hmap ▸ hP_int.aestronglyMeasurable),
    hmap, integral_fintype_prod_eq_pow φ, show Fintype.card I = n by simp [I]]
  congr 1
  have hint_mul : Integrable (fun x ↦ cosineDensity θ x * cosineDensity θ_star x) volume := by
    refine (hg₀.integrable.const_mul 3).mono'
      (hgθ.measurable.mul hg₀.measurable).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg
      (mul_nonneg (cosineDensity_nonneg θ x) (cosineDensity_nonneg θ_star x))]
    nlinarith [cosineDensity_nonneg θ_star x, cosineDensity_le_three θ x]
  rw [hg₀.integral_densityMeasure φ, show (fun x ↦ φ x * cosineDensity θ_star x) =
      fun x ↦ cosineDensity θ x * cosineDensity θ_star x + ε * cosineDensity θ_star x from
      funext fun x ↦ by dsimp [φ]; ring,
    integral_add hint_mul (hg₀.integrable.const_mul ε),
    integral_const_mul, hg₀.integral_eq_one, mul_one]

/-- **Lemma 2 (explicit `c = 19 / 10` form)**: for all `θ_star, θ ∈ [0, ∞)`, `n : ℕ`, and `ε ≥ 0`,
`𝔼_{θ_star}[∏_{i=0}^{n-1} (f_θ(X_i) + ε)] ≤ (19 / 10 + ε)^n`. -/
theorem integral_prod_cosineDensity_add_le (θ_star θ : CosineParam) (n : ℕ) {ε : ℝ}
    (hε : 0 ≤ ε) :
    ∫ ω, (∏ i ∈ Finset.range n, (cosineDensity θ (ω i) + ε))
      ∂(iidSampleMeasure cosineDensity θ_star) ≤ (19 / 10 + ε) ^ n := by
  rw [integral_prod_cosineDensity_add_eq]
  have hnn : 0 ≤ (∫ x, cosineDensity θ x * cosineDensity θ_star x) + ε :=
    add_nonneg (integral_nonneg fun x ↦
      mul_nonneg (cosineDensity_nonneg θ x) (cosineDensity_nonneg θ_star x)) hε
  exact pow_le_pow_left₀ hnn
    (by linarith [integral_cosineDensity_mul_cosineDensity_le θ θ_star]) n

/-- **Lemma 2 (existential universal constant `c < 2`)**: there exists a universal constant
`c < 2` such that `𝔼_{θ_star}[∏_{i=0}^{n-1} (f_θ(X_i) + ε)] ≤ (c + ε)^n` for all
`θ_star, θ ∈ [0, ∞)`, `n : ℕ`, and `ε ≥ 0`. -/
theorem exists_const_lt_two_integral_prod_cosineDensity_add_le :
    ∃ c < (2 : ℝ), ∀ (θ_star θ : CosineParam) (n : ℕ) {ε : ℝ}, 0 ≤ ε →
      ∫ ω, (∏ i ∈ Finset.range n, (cosineDensity θ (ω i) + ε))
        ∂(iidSampleMeasure cosineDensity θ_star) ≤ (c + ε) ^ n :=
  ⟨19 / 10, by norm_num, fun θ_star θ n _ hε ↦ integral_prod_cosineDensity_add_le θ_star θ n hε⟩

/-! ### 5. Theorem 4: Compact attainment, Borel–Cantelli bound, and MLE inconsistency -/

private lemma continuous_cosineDensity_left (x : ℝ) :
    Continuous (fun θ : CosineParam ↦ cosineDensity θ x) := by
  rw [Metric.continuous_iff]; intro θ ε hε
  have hpos : 0 < 2 * √3 + 1 := by positivity
  refine ⟨ε / (2 * √3 + 1), div_pos hε hpos, fun θ' hθ' ↦ ?_⟩
  rw [Subtype.dist_eq, Real.dist_eq] at hθ'; rw [Real.dist_eq]
  calc |cosineDensity θ' x - cosineDensity θ x|
      ≤ 2 * √3 * |(θ' : ℝ) - (θ : ℝ)| := abs_cosineDensity_sub_le θ' θ x
    _ < (2 * √3 + 1) * (ε / (2 * √3 + 1)) := by
        nlinarith [abs_nonneg ((θ' : ℝ) - (θ : ℝ)), Real.sqrt_nonneg 3]
    _ = ε := mul_div_cancel₀ ε hpos.ne'

/-- Continuity of the sample likelihood `θ ↦ sampleLikelihood cosineDensity n ω θ` on
`CosineParam`. -/
theorem continuous_sampleLikelihood_cosineDensity (n : ℕ) (ω : ℕ → ℝ) :
    Continuous (sampleLikelihood cosineDensity n ω) := by
  rw [sampleLikelihood_def]
  induction n with
  | zero => simp [continuous_const]
  | succ k ih =>
    simp_rw [Finset.prod_range_succ]; exact ih.mul (continuous_cosineDensity_left (ω k))

/-- **Weierstrass attainment on `[0, M]`**: for every `M ≥ 0`, `n : ℕ`, and `ω : ℕ → ℝ`, the
continuous sample likelihood attains its maximum on `{θ ∈ [0, ∞) | θ ≤ M}`. -/
theorem exists_isGreatest_image_sampleLikelihood_cosineDensity {M : ℝ} (hM : 0 ≤ M) (n : ℕ)
    (ω : ℕ → ℝ) :
    ∃ θ_max ∈ {θ : CosineParam | (θ : ℝ) ≤ M},
      IsGreatest (sampleLikelihood cosineDensity n ω '' {θ : CosineParam | (θ : ℝ) ≤ M})
        (sampleLikelihood cosineDensity n ω θ_max) := by
  let proj : ℝ → CosineParam := fun t ↦ ⟨max t 0, le_max_right t 0⟩
  have hK_eq : {θ : CosineParam | (θ : ℝ) ≤ M} = proj '' Set.Icc 0 M := by
    ext θ; exact ⟨fun hθ ↦ ⟨(θ : ℝ), ⟨θ.2, hθ⟩, Subtype.ext (max_eq_left θ.2)⟩,
      by rintro ⟨t, ht, rfl⟩; simp [proj, max_eq_left ht.1, ht.2]⟩
  have hK_comp : IsCompact {θ : CosineParam | (θ : ℝ) ≤ M} :=
    hK_eq ▸ isCompact_Icc.image ((continuous_id.max continuous_const).subtype_mk _)
  obtain ⟨θ_max, hθ_mem, hmax⟩ := hK_comp.exists_isMaxOn ⟨⟨0, le_rfl⟩, hM⟩
    (continuous_sampleLikelihood_cosineDensity n ω).continuousOn
  exact ⟨θ_max, hθ_mem, ⟨⟨θ_max, hθ_mem, rfl⟩, by rintro _ ⟨θ, hθ, rfl⟩; exact hmax hθ⟩⟩

private lemma ae_forall_mem_Icc_iidSampleMeasure_cosineDensity (θ_star : CosineParam) :
    ∀ᵐ ω ∂(iidSampleMeasure cosineDensity θ_star), ∀ i : ℕ, ω i ∈ Set.Icc (0 : ℝ) 1 := by
  have hg₀ := isLebesgueDensity_cosineDensity θ_star
  let G : Measure ℝ := densityMeasure (cosineDensity θ_star)
  let _ : IsProbabilityMeasure G := hg₀.isProbabilityMeasure_densityMeasure
  let _ : ∀ _ : ℕ, IsProbabilityMeasure G := fun _ ↦ inferInstance
  have hae_G : ∀ᵐ x ∂G, x ∈ Set.Icc (0 : ℝ) 1 := by
    rw [ae_iff, show {x : ℝ | x ∉ Set.Icc (0 : ℝ) 1} = (Set.Icc (0 : ℝ) 1)ᶜ from rfl,
      densityMeasure_apply _ measurableSet_Icc.compl,
      lintegral_eq_zero_iff hg₀.measurable.ennreal_ofReal]
    filter_upwards [ae_restrict_mem measurableSet_Icc.compl] with x hx
    simp [cosineDensity_of_notMem_Icc hx]
  rw [ae_all_iff]; intro i
  have hmap : (iidSampleMeasure cosineDensity θ_star).map (fun ω : ℕ → ℝ ↦ ω i) = G := by
    rw [iidSampleMeasure_def]; exact Measure.infinitePi_map_eval (fun _ : ℕ ↦ G) i
  exact (ae_map_iff (measurable_pi_apply i).aemeasurable measurableSet_Icc).mp (hmap.symm ▸ hae_G)

/-- **Step 2 almost-sure compact supremum bound**: for every `θ_star ∈ [0, ∞)`, `M ≥ 0`, and
`b > 19 / 10`, almost surely under `F_{θ_star}^∞` we eventually have
`max_{θ ∈ [0, M]} ∏_{i=0}^{n-1} f_θ(X_i) < b^n`. -/
theorem ae_eventually_sSup_sampleLikelihood_lt_pow_cosineDensity (θ_star : CosineParam)
    {M : ℝ} (hM : 0 ≤ M) {b : ℝ} (hb : 19 / 10 < b) :
    ∀ᵐ ω ∂(iidSampleMeasure cosineDensity θ_star),
      ∀ᶠ n : ℕ in atTop,
        sSup (sampleLikelihood cosineDensity n ω '' {θ : CosineParam | (θ : ℝ) ≤ M}) < b ^ n := by
  let μ : Measure (ℕ → ℝ) := iidSampleMeasure cosineDensity θ_star
  let _ : IsProbabilityMeasure μ :=
    (isLebesgueDensity_cosineDensity θ_star).isProbabilityMeasure_iidSampleMeasure
  set ε : ℝ := (b - 19 / 10) / 2
  have hε_pos : 0 < ε := by dsimp [ε]; linarith
  have hb_pos : 0 < b := by linarith
  set r : ℝ := (19 / 10 + ε) / b
  have hr_pos : 0 < r := div_pos (by linarith) hb_pos
  have hr_lt_one : r < 1 := (div_lt_one hb_pos).mpr (by dsimp [ε]; linarith)
  set δ : ℝ := ε / (4 * √3)
  have hsqrt3_pos : 0 < √3 := Real.sqrt_pos.mpr (by norm_num)
  have hδ_pos : 0 < δ := div_pos hε_pos (by positivity)
  set N : ℕ := Nat.ceil (M / δ)
  let grid : Fin (N + 1) → CosineParam :=
    fun j ↦ ⟨(j : ℝ) * δ, mul_nonneg (Nat.cast_nonneg j) hδ_pos.le⟩
  let P : Fin (N + 1) → ℕ → (ℕ → ℝ) → ℝ :=
    fun j n ω ↦ ∏ i ∈ Finset.range n, (cosineDensity (grid j) (ω i) + ε)
  let Bad : Fin (N + 1) → ℕ → Set (ℕ → ℝ) :=
    fun j n ↦ {ω | ENNReal.ofReal (b ^ n) ≤ ENNReal.ofReal (P j n ω)}
  have hBad_sum : ∀ j : Fin (N + 1), (∑' n : ℕ, μ (Bad j n)) ≠ ⊤ := fun j ↦ by
    have hBad_le : ∀ n : ℕ, μ (Bad j n) ≤ (ENNReal.ofReal r) ^ n := fun n ↦ by
      have hP_meas : Measurable (P j n) :=
        Finset.measurable_prod (Finset.range n) fun i _ ↦
          (((isLebesgueDensity_cosineDensity (grid j)).measurable.add measurable_const).comp
            (measurable_pi_apply i))
      have hP_nn : ∀ ω, 0 ≤ P j n ω := fun ω ↦
        Finset.prod_nonneg fun i _ ↦ add_nonneg (cosineDensity_nonneg _ _) hε_pos.le
      have hP_int : Integrable (P j n) μ :=
        Integrable.of_bound hP_meas.aestronglyMeasurable ((3 + ε) ^ n) (ae_of_all _ fun ω ↦ by
          rw [Real.norm_of_nonneg (hP_nn ω)]
          exact (Finset.prod_le_prod₀ (g := fun _ ↦ 3 + ε)
            (fun _ _ ↦ add_nonneg (cosineDensity_nonneg _ _) hε_pos.le)
            fun i _ ↦ by linarith [cosineDensity_le_three (grid j) (ω i)]).trans_eq (by simp))
      set thr : ℝ≥0∞ := ENNReal.ofReal (b ^ n)
      have hmarkov := mul_meas_ge_le_lintegral₀ (μ := μ) hP_meas.ennreal_ofReal.aemeasurable thr
      have hlint : ∫⁻ ω, ENNReal.ofReal (P j n ω) ∂μ ≤ thr * (ENNReal.ofReal r) ^ n := by
        rw [← ofReal_integral_eq_lintegral_ofReal hP_int (ae_of_all _ hP_nn)]
        have hbr : (19 / 10 + ε) ^ n = b ^ n * r ^ n := by
          rw [← mul_pow]; congr 1; dsimp [r]; exact (mul_div_cancel₀ _ hb_pos.ne').symm
        calc ENNReal.ofReal (∫ ω, P j n ω ∂μ)
            ≤ ENNReal.ofReal ((19 / 10 + ε) ^ n) := ENNReal.ofReal_le_ofReal
              (integral_prod_cosineDensity_add_le θ_star (grid j) n hε_pos.le)
          _ = thr * (ENNReal.ofReal r) ^ n := by
              rw [hbr, ENNReal.ofReal_mul (pow_pos hb_pos n).le, ENNReal.ofReal_pow hr_pos.le]
      exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr (pow_pos hb_pos n)).ne'
        ENNReal.ofReal_ne_top).mp (hmarkov.trans hlint)
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hBad_le)
    rw [ENNReal.tsum_geometric]
    have hr_enn : ENNReal.ofReal r < 1 := by
      rw [← ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr hr_lt_one
    exact (ENNReal.inv_lt_top.mpr (tsub_pos_iff_lt.mpr hr_enn)).ne
  filter_upwards [ae_all_iff.mpr fun j ↦ ae_eventually_notMem (hBad_sum j)] with ω hω
  filter_upwards [eventually_all.mpr hω] with n hn_good
  obtain ⟨θ_max, hθ_le_M, hgreatest⟩ :=
    exists_isGreatest_image_sampleLikelihood_cosineDensity hM n ω
  rw [hgreatest.csSup_eq]
  set k : ℕ := Nat.floor ((θ_max : ℝ) / δ)
  have hdiv_nn : 0 ≤ (θ_max : ℝ) / δ := div_nonneg θ_max.2 hδ_pos.le
  have hk_le_N : k ≤ N := by
    exact_mod_cast (Nat.floor_le hdiv_nn).trans
      ((div_le_div_of_nonneg_right hθ_le_M hδ_pos.le).trans (Nat.le_ceil (M / δ)))
  let j : Fin (N + 1) := ⟨k, Nat.lt_succ_of_le hk_le_N⟩
  have hdist_le : |(θ_max : ℝ) - (grid j : ℝ)| ≤ δ := by
    have hlo : (k : ℝ) * δ ≤ (θ_max : ℝ) := (le_div_iff₀ hδ_pos).mp (Nat.floor_le hdiv_nn)
    have hhi : (θ_max : ℝ) < ((k : ℝ) + 1) * δ := (div_lt_iff₀ hδ_pos).mp (Nat.lt_floor_add_one _)
    dsimp [grid, j]; rw [abs_of_nonneg (sub_nonneg.mpr hlo)]; linarith
  have hcov : sampleLikelihood cosineDensity n ω θ_max ≤ P j n ω := by
    rw [sampleLikelihood_apply]
    exact Finset.prod_le_prod₀ (fun i _ ↦ cosineDensity_nonneg _ _) fun i _ ↦ by
      have hlip := (le_abs_self _).trans (abs_cosineDensity_sub_le θ_max (grid j) (ω i))
      have h2δ : 2 * √3 * δ = ε / 2 := by dsimp [δ]; field_simp [hsqrt3_pos.ne']; ring
      have hmul : 2 * √3 * |(θ_max : ℝ) - (grid j : ℝ)| ≤ ε / 2 :=
        (mul_le_mul_of_nonneg_left hdist_le (by positivity)).trans_eq h2δ
      linarith
  have hnot_bad := hn_good j
  simp only [Bad, Set.mem_ofPred_eq, not_le] at hnot_bad
  exact hcov.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (pow_pos hb_pos n)).mp hnot_bad)

/-- **Theorem 4**: for every true parameter `θ_star ∈ [0, ∞)`
and every `M > 0`, eventually almost surely under `F_{θ_star}^∞`,
`max_{θ ∈ [0, M]} ∏_{i=0}^{n-1} f_θ(X_i) < sup_{θ ≥ 0} ∏_{i=0}^{n-1} f_θ(X_i)`. -/
theorem ae_eventually_max_sampleLikelihood_lt_sSup_cosineDensity (θ_star : CosineParam)
    {M : ℝ} (hM : 0 < M) :
    ∀ᵐ ω ∂(iidSampleMeasure cosineDensity θ_star),
      ∀ᶠ n : ℕ in atTop,
        sSup (sampleLikelihood cosineDensity n ω '' {θ : CosineParam | (θ : ℝ) ≤ M}) <
          sSup (Set.range (sampleLikelihood cosineDensity n ω)) := by
  filter_upwards [ae_forall_mem_Icc_iidSampleMeasure_cosineDensity θ_star,
    ae_eventually_sSup_sampleLikelihood_lt_pow_cosineDensity θ_star hM.le
      (b := 39 / 20) (by norm_num)] with ω hω_Icc hω_lt
  filter_upwards [hω_lt] with n hn
  have hpow : (39 / 20 : ℝ) ^ n ≤ (2 : ℝ) ^ n := pow_le_pow_left₀ (by positivity) (by norm_num) n
  exact hn.trans_le (hpow.trans (two_pow_le_sSup_sampleLikelihood_cosineDensity
    fun i _ ↦ hω_Icc i))

/-- **Uniform almost-sure MLE escape above every threshold**: for every `θ_star ∈ [0, ∞)`, almost
surely under `F_{θ_star}^∞`, for every `M : ℝ` and all sufficiently large `n`, every global
maximizer `θ_hat` of `sampleLikelihood cosineDensity n ω` satisfies `M < θ_hat`. -/
theorem ae_forall_eventually_lt_of_isMaxOn_sampleLikelihood_cosineDensity (θ_star : CosineParam) :
    ∀ᵐ ω ∂(iidSampleMeasure cosineDensity θ_star),
      ∀ M : ℝ, ∀ᶠ n : ℕ in atTop, ∀ θ_hat : CosineParam,
        IsMaxOn (sampleLikelihood cosineDensity n ω) Set.univ θ_hat → M < (θ_hat : ℝ) := by
  have hae_nat : ∀ᵐ ω ∂(iidSampleMeasure cosineDensity θ_star), ∀ k : ℕ, ∀ᶠ n : ℕ in atTop,
      sSup (sampleLikelihood cosineDensity n ω ''
        {θ : CosineParam | (θ : ℝ) ≤ (k : ℝ) + 1}) <
        sSup (Set.range (sampleLikelihood cosineDensity n ω)) :=
    ae_all_iff.mpr fun k ↦ ae_eventually_max_sampleLikelihood_lt_sSup_cosineDensity θ_star
      (M := (k : ℝ) + 1) (by positivity)
  filter_upwards [hae_nat] with ω hω M
  set k : ℕ := Nat.ceil (max M 0)
  have hM_le : M ≤ (k : ℝ) + 1 := by
    linarith [(le_max_left M 0).trans (Nat.le_ceil (max M 0))]
  filter_upwards [hω k] with n hn θ_hat hmle
  by_contra hnot
  have hbdd : BddAbove (sampleLikelihood cosineDensity n ω ''
      {θ : CosineParam | (θ : ℝ) ≤ (k : ℝ) + 1}) :=
    (bddAbove_range_sampleLikelihood_cosineDensity n ω).mono (Set.image_subset_range _ _)
  have hle_max : sampleLikelihood cosineDensity n ω θ_hat ≤
      sSup (sampleLikelihood cosineDensity n ω ''
        {θ : CosineParam | (θ : ℝ) ≤ (k : ℝ) + 1}) :=
    le_csSup hbdd ⟨θ_hat, (not_lt.mp hnot).trans hM_le, rfl⟩
  have hge_sup : sSup (Set.range (sampleLikelihood cosineDensity n ω)) ≤
      sampleLikelihood cosineDensity n ω θ_hat :=
    csSup_le (Set.range_nonempty _) (by rintro _ ⟨θ, rfl⟩; exact hmle trivial)
  linarith

/-- **Theorem 4 (almost-sure MLE divergence to `+∞` and inconsistency)**: for every true parameter
`θ_star ∈ [0, ∞)` and any estimator sequence `θ_hat` that eventually almost surely maximizes
`sampleLikelihood cosineDensity n ω` over `[0, ∞)`, `(θ_hat n ω : ℝ) → +∞` almost surely under
`F_{θ_star}^∞` and `θ_hat` fails almost-sure consistency at `θ_star`. -/
theorem ae_tendsto_atTop_of_isMaxOn_sampleLikelihood_cosineDensity (θ_star : CosineParam)
    {θ_hat : ℕ → (ℕ → ℝ) → CosineParam}
    (hmle : ∀ᵐ ω ∂(iidSampleMeasure cosineDensity θ_star), ∀ᶠ n : ℕ in atTop,
      IsMaxOn (sampleLikelihood cosineDensity n ω) Set.univ (θ_hat n ω)) :
    (∀ᵐ ω ∂(iidSampleMeasure cosineDensity θ_star),
      Tendsto (fun n ↦ (θ_hat n ω : ℝ)) atTop atTop) ∧
    ¬ (∀ᵐ ω ∂(iidSampleMeasure cosineDensity θ_star),
      Tendsto (fun n ↦ θ_hat n ω) atTop (𝓝 θ_star)) := by
  let _ : IsProbabilityMeasure (iidSampleMeasure cosineDensity θ_star) :=
    (isLebesgueDensity_cosineDensity θ_star).isProbabilityMeasure_iidSampleMeasure
  have hdiv : ∀ᵐ ω ∂(iidSampleMeasure cosineDensity θ_star),
      Tendsto (fun n ↦ (θ_hat n ω : ℝ)) atTop atTop := by
    filter_upwards [ae_forall_eventually_lt_of_isMaxOn_sampleLikelihood_cosineDensity θ_star,
      hmle] with ω hω_escape hω_mle
    rw [Filter.tendsto_atTop]; intro b
    filter_upwards [hω_escape b, hω_mle] with n hn_gt hn_max
    exact (hn_gt (θ_hat n ω) hn_max).le
  refine ⟨hdiv, fun hcons ↦ ?_⟩
  obtain ⟨ω, hω_div, hω_cons⟩ := (hdiv.and hcons).exists
  exact not_tendsto_nhds_of_tendsto_atTop hω_div (θ_star : ℝ)
    ((continuous_subtype_val.tendsto θ_star).comp hω_cons)

end Papers.arxiv_2504_11360
