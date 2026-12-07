module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hai Huang, "Directed Information
   $γ$-covering: An Information-Theoretic Framework for Context Engineering", arXiv:2510.00079
   (v1), https://arxiv.org/abs/2510.00079v1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_00079.EmpiricalPredictiveness
public import Mathlib.Probability.Moments.SubGaussian

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Estimator Consistency via Azuma–Hoeffding (Theorem 3.2 and Appendix A.2)

Formalizes the concentration and consistency bounds for `empiricalPredictiveness` in Section 3.2
and Appendix A.2 of Hai Huang, *"Directed Information $\gamma$-covering: An Information-Theoretic
Framework for Context Engineering"* (`arXiv:2510.00079v1`):

- **Azuma–Hoeffding concentration (`main.tex` L560–578)**:
  `twoSided_azumaHoeffding_subgaussian` and `sampleComplexity_azumaHoeffding_subgaussian` for
  conditionally sub-Gaussian martingale differences.
- **Headline Theorem 3.2 (`thm:consistency`, `main.tex` L176–185)**:
  `estimator_consistency_tail` and `estimator_consistency_high_prob` achieving the $\varepsilon$
  deterministic approximation bias for genuine normalized conditional probability models via Gibbs'
  inequality. Applying Azuma–Hoeffding (`HasCondSubgaussianMGF`) to the unconditionally centered
  deviations $\xi_t = s_t^\theta - \mathbb{E}_P[s_t^\theta]$ requires the conditional-mean
  constancy / martingale-difference condition
  $\mathbb{E}_P[s_t^\theta \mid \mathcal{F}_{t-1}] = \mathbb{E}_P[s_t^\theta]$ a.s., which is
  stronger than bare `(A1)+(A2)` when $T_j \ge 2$.
- **Appendix A.2 unnormalized $2\varepsilon$ and truncation bounds (`main.tex` L546–588)**:
  `perTokenLogRatio_sub_le_two_mul`, `avg_perTokenLogRatio_sub_le_two_mul`,
  `avg_perTokenLogRatio_sub_le_two_mul_add_trunc`, `estimator_consistency_tail_two_eps`, and
  `estimator_consistency_high_prob_two_eps`, formulated under support-guarded Assumption (A1)
  (guarding against `Real.log 0 = 0` outside the reference support).

## Main declarations

- `Papers.arxiv_2510_00079.twoSided_azumaHoeffding_subgaussian`,
  `Papers.arxiv_2510_00079.sampleComplexity_azumaHoeffding_subgaussian`
- `Papers.arxiv_2510_00079.estimator_consistency_tail`,
  `Papers.arxiv_2510_00079.estimator_consistency_high_prob`
- `Papers.arxiv_2510_00079.perTokenLogRatio_sub_le_two_mul`,
  `Papers.arxiv_2510_00079.avg_perTokenLogRatio_sub_le_two_mul`,
  `Papers.arxiv_2510_00079.avg_perTokenLogRatio_sub_le_two_mul_add_trunc`,
  `Papers.arxiv_2510_00079.estimator_consistency_tail_two_eps`,
  `Papers.arxiv_2510_00079.estimator_consistency_high_prob_two_eps`
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory InformationTheory Set

namespace Papers.arxiv_2510_00079

/-! ### 1. Azuma–Hoeffding Concentration and Theorem 3.2 Consistency -/

section EstimatorConsistency

/-- **Two-sided Azuma–Hoeffding concentration for conditionally sub-Gaussian martingale
differences (Appendix A.2 part (B), `main.tex` L569–571)**:
for any $u \ge 0$ and $T > 0$,
$$P\left(\left|\frac{1}{T}\sum_{t=0}^{T-1} \xi_t\right| \ge u\right) \le
2\exp\!\left(-\frac{T u^2}{2 \sigma^2}\right).$$ -/
theorem twoSided_azumaHoeffding_subgaussian {Ω : Type*} {mΩ : MeasurableSpace Ω}
    [StandardBorelSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {ξ : ℕ → Ω → ℝ} {σSq : ℝ≥0} {T : ℕ} (h_adapted : StronglyAdapted ℱ ξ)
    (h0 : HasSubgaussianMGF (ξ 0) σSq P)
    (h_subG : ∀ k < T - 1, HasCondSubgaussianMGF (ℱ k) (ℱ.le k) (ξ (k + 1)) σSq P)
    (hT : 0 < T) {u : ℝ} (hu : 0 ≤ u) :
    P.real {ω | u ≤ |(T : ℝ)⁻¹ * ∑ k ∈ Finset.range T, ξ k ω|} ≤
      2 * Real.exp (-(T : ℝ) * u ^ 2 / (2 * (σSq : ℝ))) := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.2 hT
  have hTu : 0 ≤ (T : ℝ) * u := mul_nonneg hT_pos.le hu
  have hpos_tail :=
    measure_sum_ge_le_of_hasCondSubgaussianMGF (cY := fun _ ↦ σSq) h_adapted h0 T h_subG hTu
  have hneg_tail :=
    measure_sum_ge_le_of_hasCondSubgaussianMGF (cY := fun _ ↦ σSq) h_adapted.neg h0.neg T
      (fun k hk ↦ Kernel.HasSubgaussianMGF.neg (h_subG k hk)) hTu
  have hsum_const : (∑ _k ∈ Finset.range T, σSq : ℝ≥0) = (T : ℝ≥0) * σSq := by
    simp [nsmul_eq_mul]
  rw [hsum_const, NNReal.coe_mul, NNReal.coe_natCast] at hpos_tail hneg_tail
  have hexp_eq :
      -((T : ℝ) * u) ^ 2 / (2 * ((T : ℝ) * (σSq : ℝ))) =
        -(T : ℝ) * u ^ 2 / (2 * (σSq : ℝ)) := by
    by_cases hσ : (σSq : ℝ) = 0
    · simp [hσ]
    · field_simp [hT_pos.ne', hσ]
  rw [hexp_eq] at hpos_tail hneg_tail
  have hunion :
      {ω | u ≤ |(T : ℝ)⁻¹ * ∑ k ∈ Finset.range T, ξ k ω|} ⊆
        {ω | (T : ℝ) * u ≤ ∑ k ∈ Finset.range T, ξ k ω} ∪
          {ω | (T : ℝ) * u ≤ ∑ k ∈ Finset.range T, (-ξ) k ω} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_union, Pi.neg_apply, Finset.sum_neg_distrib] at hω ⊢
    rw [abs_mul, abs_of_pos (inv_pos.2 hT_pos), inv_mul_eq_div, le_div_iff₀ hT_pos,
      mul_comm _ (T : ℝ), le_abs] at hω
    rcases hω with h | h
    · exact Or.inl h
    · exact Or.inr (by linarith)
  calc
    P.real {ω | u ≤ |(T : ℝ)⁻¹ * ∑ k ∈ Finset.range T, ξ k ω|}
        ≤ P.real ({ω | (T : ℝ) * u ≤ ∑ k ∈ Finset.range T, ξ k ω} ∪
            {ω | (T : ℝ) * u ≤ ∑ k ∈ Finset.range T, (-ξ) k ω}) := measureReal_mono hunion
    _ ≤ P.real {ω | (T : ℝ) * u ≤ ∑ k ∈ Finset.range T, ξ k ω} +
          P.real {ω | (T : ℝ) * u ≤ ∑ k ∈ Finset.range T, (-ξ) k ω} := measureReal_union_le _ _
    _ ≤ Real.exp (-(T : ℝ) * u ^ 2 / (2 * (σSq : ℝ))) +
          Real.exp (-(T : ℝ) * u ^ 2 / (2 * (σSq : ℝ))) := add_le_add hpos_tail hneg_tail
    _ = 2 * Real.exp (-(T : ℝ) * u ^ 2 / (2 * (σSq : ℝ))) := by ring

/-- **Explicit $O_{\mathbb{P}}(1/\sqrt{T})$ high-probability bound (`main.tex` L576–578)**:
for any $\delta \in (0, 1)$, with probability at least $1 - \delta$,
$$\left|\frac{1}{T}\sum_{t=0}^{T-1} \xi_t\right| < \sigma \sqrt{\frac{2\log(2/\delta)}{T}}.$$ -/
theorem sampleComplexity_azumaHoeffding_subgaussian {Ω : Type*} {mΩ : MeasurableSpace Ω}
    [StandardBorelSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {ξ : ℕ → Ω → ℝ} {σSq : ℝ≥0} {T : ℕ} (hσ : 0 < (σSq : ℝ))
    (h_adapted : StronglyAdapted ℱ ξ) (h0 : HasSubgaussianMGF (ξ 0) σSq P)
    (h_subG : ∀ k < T - 1, HasCondSubgaussianMGF (ℱ k) (ℱ.le k) (ξ (k + 1)) σSq P)
    (hT : 0 < T) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    1 - δ ≤ P.real {ω | |(T : ℝ)⁻¹ * ∑ k ∈ Finset.range T, ξ k ω| <
      Real.sqrt (2 * (σSq : ℝ) * Real.log (2 / δ) / (T : ℝ))} := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.2 hT
  have hlog_pos : 0 < Real.log (2 / δ) :=
    Real.log_pos ((one_lt_div hδ0).2 (by linarith))
  let u := Real.sqrt (2 * (σSq : ℝ) * Real.log (2 / δ) / (T : ℝ))
  have hu_nn : 0 ≤ u := Real.sqrt_nonneg _
  have hu_sq : u ^ 2 = 2 * (σSq : ℝ) * Real.log (2 / δ) / (T : ℝ) :=
    Real.sq_sqrt (by positivity)
  have htail := twoSided_azumaHoeffding_subgaussian h_adapted h0 h_subG hT hu_nn
  have hexp_val : 2 * Real.exp (-(T : ℝ) * u ^ 2 / (2 * (σSq : ℝ))) = δ := by
    have harg : -(T : ℝ) * u ^ 2 / (2 * (σSq : ℝ)) = -Real.log (2 / δ) := by
      rw [hu_sq]
      field_simp [hT_pos.ne', hσ.ne']
    rw [harg, Real.exp_neg, Real.exp_log (div_pos two_pos hδ0)]
    field_simp [hδ0.ne']
  have hmeas_sum : Measurable (fun ω ↦ |(T : ℝ)⁻¹ * ∑ k ∈ Finset.range T, ξ k ω|) := by
    refine (Measurable.const_mul ?_ ((T : ℝ)⁻¹)).norm
    exact Finset.measurable_fun_sum (Finset.range T) fun k _ ↦
      ((h_adapted k).mono (ℱ.le k)).measurable
  have hcompl :
      P.real {ω | |(T : ℝ)⁻¹ * ∑ k ∈ Finset.range T, ξ k ω| < u} +
        P.real {ω | u ≤ |(T : ℝ)⁻¹ * ∑ k ∈ Finset.range T, ξ k ω|} = 1 := by
    have hset : {ω | u ≤ |(T : ℝ)⁻¹ * ∑ k ∈ Finset.range T, ξ k ω|} =
        {ω | |(T : ℝ)⁻¹ * ∑ k ∈ Finset.range T, ξ k ω| < u}ᶜ := by
      ext ω; simp [not_lt]
    rw [hset, probReal_add_probReal_compl (measurableSet_lt hmeas_sum measurable_const)]
  linarith

private lemma avg_centered_perTokenLogRatio_eq {Ω V₁ V₂ : Type*} [MeasurableSpace Ω]
    {T₁ T₂ : ℕ}
    {pCond : (t : Fin T₂) → (Fin t.val → V₂) → V₂ → ℝ}
    {pCondGiven :
      (t : Fin T₂) → (Fin t.val → V₂) → ({s : Fin T₁ // s.val ≤ t.val} → V₁) → V₂ → ℝ}
    {C₁ : Ω → (Fin T₁ → V₁)} {C₂ : Ω → (Fin T₂ → V₂)} {P : Measure Ω} {ξ : ℕ → Ω → ℝ}
    (hξ : ∀ (k : ℕ) (hk : k < T₂) (ω : Ω),
      ξ k ω = perTokenLogRatio pCond pCondGiven (C₁ ω) (C₂ ω) ⟨k, hk⟩ -
        ∫ ω', perTokenLogRatio pCond pCondGiven (C₁ ω') (C₂ ω') ⟨k, hk⟩ ∂P) (ω : Ω) :
    (T₂ : ℝ)⁻¹ * ∑ k ∈ Finset.range T₂, ξ k ω =
      empiricalPredictiveness pCond pCondGiven (C₁ ω) (C₂ ω) -
        (T₂ : ℝ)⁻¹ * ∑ t : Fin T₂,
          ∫ ω', perTokenLogRatio pCond pCondGiven (C₁ ω') (C₂ ω') t ∂P := by
  have hrange :
      ∑ k ∈ Finset.range T₂, ξ k ω =
        ∑ t : Fin T₂,
          (perTokenLogRatio pCond pCondGiven (C₁ ω) (C₂ ω) t -
            ∫ ω', perTokenLogRatio pCond pCondGiven (C₁ ω') (C₂ ω') t ∂P) := by
    rw [← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun t _ ↦ hξ t.val t.isLt ω
  rw [hrange, Finset.sum_sub_distrib, mul_sub, ← empiricalPredictiveness_eq_avg_perTokenLogRatio]

private lemma avg_centered_refPerTokenLogRatio_eq {Ω V₁ V₂ : Type*} [MeasurableSpace Ω]
    [Fintype V₁] [Fintype V₂]
    [MeasurableSpace V₁] [MeasurableSingletonClass V₁]
    [MeasurableSpace V₂] [MeasurableSingletonClass V₂] {T₁ T₂ : ℕ}
    {C₁ : Ω → (Fin T₁ → V₁)} {C₂ : Ω → (Fin T₂ → V₂)} {P : Measure Ω} [IsProbabilityMeasure P]
    (h₁ : AEMeasurable C₁ P) (h₂ : AEMeasurable C₂ P) {ξ : ℕ → Ω → ℝ}
    (hξ : ∀ (k : ℕ) (hk : k < T₂) (ω : Ω),
      ξ k ω = refPerTokenLogRatio C₁ C₂ P ⟨k, hk⟩ ω -
        ∫ ω', refPerTokenLogRatio C₁ C₂ P ⟨k, hk⟩ ω' ∂P) (ω : Ω) :
    (T₂ : ℝ)⁻¹ * ∑ k ∈ Finset.range T₂, ξ k ω =
      (T₂ : ℝ)⁻¹ * ∑ t : Fin T₂, refPerTokenLogRatio C₁ C₂ P t ω -
        (T₂ : ℝ)⁻¹ * directedInfo C₁ C₂ P := by
  have hrange :
      ∑ k ∈ Finset.range T₂, ξ k ω =
        ∑ t : Fin T₂,
          (refPerTokenLogRatio C₁ C₂ P t ω - ∫ ω', refPerTokenLogRatio C₁ C₂ P t ω' ∂P) := by
    rw [← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun t _ ↦ hξ t.val t.isLt ω
  rw [hrange, Finset.sum_sub_distrib, mul_sub,
    avg_integral_refPerTokenLogRatio_eq_directedInfo_rate h₁ h₂]

/-- **Theorem 3.2 (`thm:consistency`, Tail form, `main.tex` L176–185)**:
for genuine normalized conditional distributions `pCond` and `pCondGiven` satisfying
support-guarded Assumption (A1) with uniform log-likelihood error $\varepsilon$ and Assumption
(A2) via `HasSubgaussianMGF` and `HasCondSubgaussianMGF` for the unconditionally centered
deviations $\xi_t = s_t^\theta - \mathbb{E}_P[s_t^\theta]$ of variance proxy $\sigma^2$, for
every $u \ge 0$,
$$P\left(\left|\hat{w}_{i \to j} - \frac{1}{T_j} \mathrm{DI}_{i \to j}\right| \ge
\varepsilon + u\right) \le 2\exp\!\left(-\frac{T_j u^2}{2\sigma^2}\right).$$
Applying Azuma–Hoeffding to the unconditionally centered deviations
$\xi_t = s_t^\theta - \mathbb{E}_P[s_t^\theta]$ requires the conditional-mean constancy /
martingale-difference condition
$\mathbb{E}_P[s_t^\theta \mid \mathcal{F}_{t-1}] = \mathbb{E}_P[s_t^\theta]$ a.s. (captured via
`HasCondSubgaussianMGF`), which is stronger than bare `(A1)+(A2)` when $T_j \ge 2$. -/
theorem estimator_consistency_tail {Ω V₁ V₂ : Type*} {mΩ : MeasurableSpace Ω}
    [StandardBorelSpace Ω] [Fintype V₁] [Fintype V₂]
    [MeasurableSpace V₁] [MeasurableSingletonClass V₁]
    [MeasurableSpace V₂] [MeasurableSingletonClass V₂] {T₁ T₂ : ℕ} [NeZero T₂]
    {pCond : (t : Fin T₂) → (Fin t.val → V₂) → V₂ → ℝ}
    {pCondGiven :
      (t : Fin T₂) → (Fin t.val → V₂) → ({s : Fin T₁ // s.val ≤ t.val} → V₁) → V₂ → ℝ}
    {C₁ : Ω → (Fin T₁ → V₁)} {C₂ : Ω → (Fin T₂ → V₂)} {P : Measure Ω} [IsProbabilityMeasure P]
    (h₁ : AEMeasurable C₁ P) (h₂ : AEMeasurable C₂ P)
    (hpCond_nonneg : ∀ (t : Fin T₂) (yPrev : Fin t.val → V₂) (y : V₂), 0 ≤ pCond t yPrev y)
    (hpCond_sum : ∀ (t : Fin T₂) (yPrev : Fin t.val → V₂), ∑ y : V₂, pCond t yPrev y = 1)
    (hpCondGiven_nonneg : ∀ (t : Fin T₂) (yPrev : Fin t.val → V₂)
      (xPrefix : {s : Fin T₁ // s.val ≤ t.val} → V₁) (y : V₂),
      0 ≤ pCondGiven t yPrev xPrefix y)
    (hpCondGiven_sum : ∀ (t : Fin T₂) (yPrev : Fin t.val → V₂)
      (xPrefix : {s : Fin T₁ // s.val ≤ t.val} → V₁),
      ∑ y : V₂, pCondGiven t yPrev xPrefix y = 1)
    {ε : ℝ}
    (hA1Given : ∀ (t : Fin T₂) (yPrev : Fin t.val → V₂)
      (xPrefix : {s : Fin T₁ // s.val ≤ t.val} → V₁) (y : V₂),
      0 < refTokenCondProbGiven C₁ C₂ P t yPrev xPrefix y →
        0 < pCondGiven t yPrev xPrefix y ∧
          |Real.log (pCondGiven t yPrev xPrefix y) -
            Real.log (refTokenCondProbGiven C₁ C₂ P t yPrev xPrefix y)| ≤ ε)
    (hA1Uncond : ∀ (t : Fin T₂) (yPrev : Fin t.val → V₂) (y : V₂),
      0 < refTokenCondProb C₂ P t yPrev y →
        0 < pCond t yPrev y ∧
          |Real.log (pCond t yPrev y) - Real.log (refTokenCondProb C₂ P t yPrev y)| ≤ ε)
    {ℱ : Filtration ℕ mΩ} {σSq : ℝ≥0} {ξ : ℕ → Ω → ℝ}
    (hξ : ∀ (k : ℕ) (hk : k < T₂) (ω : Ω),
      ξ k ω = perTokenLogRatio pCond pCondGiven (C₁ ω) (C₂ ω) ⟨k, hk⟩ -
        ∫ ω', perTokenLogRatio pCond pCondGiven (C₁ ω') (C₂ ω') ⟨k, hk⟩ ∂P)
    (h_adapted : StronglyAdapted ℱ ξ)
    (h0 : HasSubgaussianMGF (ξ 0) σSq P)
    (h_subG : ∀ k < T₂ - 1, HasCondSubgaussianMGF (ℱ k) (ℱ.le k) (ξ (k + 1)) σSq P)
    {u : ℝ} (hu : 0 ≤ u) :
    P.real {ω | ε + u ≤
      |empiricalPredictiveness pCond pCondGiven (C₁ ω) (C₂ ω) -
        (T₂ : ℝ)⁻¹ * directedInfo C₁ C₂ P|} ≤
      2 * Real.exp (-(T₂ : ℝ) * u ^ 2 / (2 * (σSq : ℝ))) := by
  have hbias := avg_integral_perTokenLogRatio_sub_directedInfo_rate_le h₁ h₂ hpCond_nonneg
    hpCond_sum hpCondGiven_nonneg hpCondGiven_sum hA1Given hA1Uncond
  have hsub :
      {ω | ε + u ≤
        |empiricalPredictiveness pCond pCondGiven (C₁ ω) (C₂ ω) -
          (T₂ : ℝ)⁻¹ * directedInfo C₁ C₂ P|} ⊆
        {ω | u ≤ |(T₂ : ℝ)⁻¹ * ∑ k ∈ Finset.range T₂, ξ k ω|} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    rw [avg_centered_perTokenLogRatio_eq hξ]
    have htri := abs_sub_le
      (empiricalPredictiveness pCond pCondGiven (C₁ ω) (C₂ ω))
      ((T₂ : ℝ)⁻¹ * ∑ t : Fin T₂, ∫ ω', perTokenLogRatio pCond pCondGiven (C₁ ω') (C₂ ω') t ∂P)
      ((T₂ : ℝ)⁻¹ * directedInfo C₁ C₂ P)
    linarith
  exact (measureReal_mono hsub).trans
    (twoSided_azumaHoeffding_subgaussian h_adapted h0 h_subG (NeZero.pos T₂) hu)

/-- **Theorem 3.2 (`thm:consistency`, High-probability $O_{\mathbb{P}}(1/\sqrt{T_j})$ rate form,
`main.tex` L182–184)**:
for genuine normalized conditional distributions `pCond` and `pCondGiven` satisfying
support-guarded Assumption (A1) with error $\varepsilon$ and `HasSubgaussianMGF` /
`HasCondSubgaussianMGF` for the unconditionally centered differences
$\xi_t = s_t^\theta - \mathbb{E}_P[s_t^\theta]$ with variance proxy $\sigma^2 > 0$, for any
$\delta \in (0, 1)$, with probability at least $1 - \delta$,
$$\left|\hat{w}_{i \to j} - \frac{1}{T_j} \mathrm{DI}_{i \to j}\right| \le
\varepsilon + \sigma \sqrt{\frac{2\log(2/\delta)}{T_j}}.$$
Applying Azuma–Hoeffding to the unconditionally centered deviations
$\xi_t = s_t^\theta - \mathbb{E}_P[s_t^\theta]$ requires the conditional-mean constancy /
martingale-difference condition
$\mathbb{E}_P[s_t^\theta \mid \mathcal{F}_{t-1}] = \mathbb{E}_P[s_t^\theta]$ a.s. (captured via
`HasCondSubgaussianMGF`), which is stronger than bare `(A1)+(A2)` when $T_j \ge 2$. -/
theorem estimator_consistency_high_prob {Ω V₁ V₂ : Type*} {mΩ : MeasurableSpace Ω}
    [StandardBorelSpace Ω] [Fintype V₁] [Fintype V₂]
    [MeasurableSpace V₁] [MeasurableSingletonClass V₁]
    [MeasurableSpace V₂] [MeasurableSingletonClass V₂] {T₁ T₂ : ℕ} [NeZero T₂]
    {pCond : (t : Fin T₂) → (Fin t.val → V₂) → V₂ → ℝ}
    {pCondGiven :
      (t : Fin T₂) → (Fin t.val → V₂) → ({s : Fin T₁ // s.val ≤ t.val} → V₁) → V₂ → ℝ}
    {C₁ : Ω → (Fin T₁ → V₁)} {C₂ : Ω → (Fin T₂ → V₂)} {P : Measure Ω} [IsProbabilityMeasure P]
    (h₁ : AEMeasurable C₁ P) (h₂ : AEMeasurable C₂ P)
    (hpCond_nonneg : ∀ (t : Fin T₂) (yPrev : Fin t.val → V₂) (y : V₂), 0 ≤ pCond t yPrev y)
    (hpCond_sum : ∀ (t : Fin T₂) (yPrev : Fin t.val → V₂), ∑ y : V₂, pCond t yPrev y = 1)
    (hpCondGiven_nonneg : ∀ (t : Fin T₂) (yPrev : Fin t.val → V₂)
      (xPrefix : {s : Fin T₁ // s.val ≤ t.val} → V₁) (y : V₂),
      0 ≤ pCondGiven t yPrev xPrefix y)
    (hpCondGiven_sum : ∀ (t : Fin T₂) (yPrev : Fin t.val → V₂)
      (xPrefix : {s : Fin T₁ // s.val ≤ t.val} → V₁),
      ∑ y : V₂, pCondGiven t yPrev xPrefix y = 1)
    {ε : ℝ}
    (hA1Given : ∀ (t : Fin T₂) (yPrev : Fin t.val → V₂)
      (xPrefix : {s : Fin T₁ // s.val ≤ t.val} → V₁) (y : V₂),
      0 < refTokenCondProbGiven C₁ C₂ P t yPrev xPrefix y →
        0 < pCondGiven t yPrev xPrefix y ∧
          |Real.log (pCondGiven t yPrev xPrefix y) -
            Real.log (refTokenCondProbGiven C₁ C₂ P t yPrev xPrefix y)| ≤ ε)
    (hA1Uncond : ∀ (t : Fin T₂) (yPrev : Fin t.val → V₂) (y : V₂),
      0 < refTokenCondProb C₂ P t yPrev y →
        0 < pCond t yPrev y ∧
          |Real.log (pCond t yPrev y) - Real.log (refTokenCondProb C₂ P t yPrev y)| ≤ ε)
    {ℱ : Filtration ℕ mΩ} {σSq : ℝ≥0} (hσ : 0 < (σSq : ℝ)) {ξ : ℕ → Ω → ℝ}
    (hξ : ∀ (k : ℕ) (hk : k < T₂) (ω : Ω),
      ξ k ω = perTokenLogRatio pCond pCondGiven (C₁ ω) (C₂ ω) ⟨k, hk⟩ -
        ∫ ω', perTokenLogRatio pCond pCondGiven (C₁ ω') (C₂ ω') ⟨k, hk⟩ ∂P)
    (h_adapted : StronglyAdapted ℱ ξ)
    (h0 : HasSubgaussianMGF (ξ 0) σSq P)
    (h_subG : ∀ k < T₂ - 1, HasCondSubgaussianMGF (ℱ k) (ℱ.le k) (ξ (k + 1)) σSq P)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    1 - δ ≤ P.real {ω |
      |empiricalPredictiveness pCond pCondGiven (C₁ ω) (C₂ ω) -
        (T₂ : ℝ)⁻¹ * directedInfo C₁ C₂ P| ≤
      ε + Real.sqrt (2 * (σSq : ℝ) * Real.log (2 / δ) / (T₂ : ℝ))} := by
  have hbias := avg_integral_perTokenLogRatio_sub_directedInfo_rate_le h₁ h₂ hpCond_nonneg
    hpCond_sum hpCondGiven_nonneg hpCondGiven_sum hA1Given hA1Uncond
  have hsub :
      {ω | |(T₂ : ℝ)⁻¹ * ∑ k ∈ Finset.range T₂, ξ k ω| <
        Real.sqrt (2 * (σSq : ℝ) * Real.log (2 / δ) / (T₂ : ℝ))} ⊆
      {ω | |empiricalPredictiveness pCond pCondGiven (C₁ ω) (C₂ ω) -
        (T₂ : ℝ)⁻¹ * directedInfo C₁ C₂ P| ≤
        ε + Real.sqrt (2 * (σSq : ℝ) * Real.log (2 / δ) / (T₂ : ℝ))} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    rw [avg_centered_perTokenLogRatio_eq hξ] at hω
    have htri := abs_sub_le
      (empiricalPredictiveness pCond pCondGiven (C₁ ω) (C₂ ω))
      ((T₂ : ℝ)⁻¹ * ∑ t : Fin T₂, ∫ ω', perTokenLogRatio pCond pCondGiven (C₁ ω') (C₂ ω') t ∂P)
      ((T₂ : ℝ)⁻¹ * directedInfo C₁ C₂ P)
    linarith
  exact (sampleComplexity_azumaHoeffding_subgaussian hσ h_adapted h0 h_subG (NeZero.pos T₂)
    hδ0 hδ1).trans (measureReal_mono hsub)

/-- Pointwise per-token log-ratio approximation error (`main.tex` L546–552):
when all four evaluated conditional probabilities are strictly positive (guarding against
`Real.log 0 = 0`) and both conditional and unconditional log-likelihoods differ from $p^\star$ by
at most $\varepsilon$, $|s_t^\theta - s_t^\star| \le 2\varepsilon$. -/
theorem perTokenLogRatio_sub_le_two_mul {T₁ T₂ : ℕ} {V₁ V₂ : Type*}
    {pCond : (t : Fin T₂) → (Fin t.val → V₂) → V₂ → ℝ}
    {pCondGiven :
      (t : Fin T₂) → (Fin t.val → V₂) → ({s : Fin T₁ // s.val ≤ t.val} → V₁) → V₂ → ℝ}
    {pStarCond : (t : Fin T₂) → (Fin t.val → V₂) → V₂ → ℝ}
    {pStarCondGiven :
      (t : Fin T₂) → (Fin t.val → V₂) → ({s : Fin T₁ // s.val ≤ t.val} → V₁) → V₂ → ℝ}
    {x : Fin T₁ → V₁} {y : Fin T₂ → V₂} {t : Fin T₂} {ε : ℝ}
    (hpG_pos : 0 < pCondGiven t (fun s : Fin t.val ↦ y ⟨s.val, s.isLt.trans t.isLt⟩)
      (fun s : {s : Fin T₁ // s.val ≤ t.val} ↦ x s.1) (y t))
    (hpSG_pos : 0 < pStarCondGiven t (fun s : Fin t.val ↦ y ⟨s.val, s.isLt.trans t.isLt⟩)
      (fun s : {s : Fin T₁ // s.val ≤ t.val} ↦ x s.1) (y t))
    (hpU_pos : 0 < pCond t (fun s : Fin t.val ↦ y ⟨s.val, s.isLt.trans t.isLt⟩) (y t))
    (hpSU_pos : 0 < pStarCond t (fun s : Fin t.val ↦ y ⟨s.val, s.isLt.trans t.isLt⟩) (y t))
    (hGiven :
      |Real.log (pCondGiven t (fun s : Fin t.val ↦ y ⟨s.val, s.isLt.trans t.isLt⟩)
          (fun s : {s : Fin T₁ // s.val ≤ t.val} ↦ x s.1) (y t)) -
        Real.log (pStarCondGiven t (fun s : Fin t.val ↦ y ⟨s.val, s.isLt.trans t.isLt⟩)
          (fun s : {s : Fin T₁ // s.val ≤ t.val} ↦ x s.1) (y t))| ≤ ε)
    (hUncond :
      |Real.log (pCond t (fun s : Fin t.val ↦ y ⟨s.val, s.isLt.trans t.isLt⟩) (y t)) -
        Real.log (pStarCond t (fun s : Fin t.val ↦ y ⟨s.val, s.isLt.trans t.isLt⟩) (y t))| ≤ ε) :
    |perTokenLogRatio pCond pCondGiven x y t -
      perTokenLogRatio pStarCond pStarCondGiven x y t| ≤ 2 * ε := by
  have hG_div :
      Real.log (pCondGiven t (fun s : Fin t.val ↦ y ⟨s.val, s.isLt.trans t.isLt⟩)
          (fun s : {s : Fin T₁ // s.val ≤ t.val} ↦ x s.1) (y t) /
        pStarCondGiven t (fun s : Fin t.val ↦ y ⟨s.val, s.isLt.trans t.isLt⟩)
          (fun s : {s : Fin T₁ // s.val ≤ t.val} ↦ x s.1) (y t)) =
      Real.log (pCondGiven t (fun s : Fin t.val ↦ y ⟨s.val, s.isLt.trans t.isLt⟩)
          (fun s : {s : Fin T₁ // s.val ≤ t.val} ↦ x s.1) (y t)) -
        Real.log (pStarCondGiven t (fun s : Fin t.val ↦ y ⟨s.val, s.isLt.trans t.isLt⟩)
          (fun s : {s : Fin T₁ // s.val ≤ t.val} ↦ x s.1) (y t)) :=
    Real.log_div hpG_pos.ne' hpSG_pos.ne'
  have hU_div :
      Real.log (pCond t (fun s : Fin t.val ↦ y ⟨s.val, s.isLt.trans t.isLt⟩) (y t) /
        pStarCond t (fun s : Fin t.val ↦ y ⟨s.val, s.isLt.trans t.isLt⟩) (y t)) =
      Real.log (pCond t (fun s : Fin t.val ↦ y ⟨s.val, s.isLt.trans t.isLt⟩) (y t)) -
        Real.log (pStarCond t (fun s : Fin t.val ↦ y ⟨s.val, s.isLt.trans t.isLt⟩) (y t)) :=
    Real.log_div hpU_pos.ne' hpSU_pos.ne'
  have hdecomp :
      perTokenLogRatio pCond pCondGiven x y t -
        perTokenLogRatio pStarCond pStarCondGiven x y t =
      Real.log (pCondGiven t (fun s : Fin t.val ↦ y ⟨s.val, s.isLt.trans t.isLt⟩)
          (fun s : {s : Fin T₁ // s.val ≤ t.val} ↦ x s.1) (y t) /
        pStarCondGiven t (fun s : Fin t.val ↦ y ⟨s.val, s.isLt.trans t.isLt⟩)
          (fun s : {s : Fin T₁ // s.val ≤ t.val} ↦ x s.1) (y t)) -
      Real.log (pCond t (fun s : Fin t.val ↦ y ⟨s.val, s.isLt.trans t.isLt⟩) (y t) /
        pStarCond t (fun s : Fin t.val ↦ y ⟨s.val, s.isLt.trans t.isLt⟩) (y t)) := by
    rw [perTokenLogRatio_def, perTokenLogRatio_def, hG_div, hU_div]
    ring
  rw [hdecomp]
  rw [← hG_div] at hGiven
  rw [← hU_div] at hUncond
  exact (abs_sub _ _).trans (by linarith)

private lemma ae_measureReal_map_singleton_pos {Ω α : Type*} [MeasurableSpace Ω] [Countable α]
    [MeasurableSpace α] {P : Measure Ω} [IsFiniteMeasure P] {W : Ω → α}
    (hW : AEMeasurable W P) :
    ∀ᵐ ω ∂P, 0 < (P.map W).real {W ω} := by
  have hae : ∀ᵐ a ∂(P.map W), 0 < (P.map W).real {a} :=
    ae_iff_of_countable.2 fun a ha ↦ by
      rw [Measure.real]
      exact ENNReal.toReal_pos ha (measure_ne_top (P.map W) {a})
  exact ae_of_ae_map hW hae

private lemma ae_refTokenCondProb_pos {Ω V₁ V₂ : Type*} [MeasurableSpace Ω]
    [Finite V₁] [Finite V₂]
    [MeasurableSpace V₁] [MeasurableSingletonClass V₁]
    [MeasurableSpace V₂] [MeasurableSingletonClass V₂] {T₁ T₂ : ℕ}
    {C₁ : Ω → (Fin T₁ → V₁)} {C₂ : Ω → (Fin T₂ → V₂)} {P : Measure Ω} [IsProbabilityMeasure P]
    (h₁ : AEMeasurable C₁ P) (h₂ : AEMeasurable C₂ P) :
    ∀ᵐ ω ∂P, ∀ t : Fin T₂,
      0 < refTokenCondProbGiven C₁ C₂ P t (tokenStrictPrefix C₂ t ω)
          (tokenCausalPrefix C₁ t.val ω) (tokenAt C₂ t ω) ∧
        0 < refTokenCondProb C₂ P t (tokenStrictPrefix C₂ t ω) (tokenAt C₂ t ω) := by
  refine ae_all_iff.2 fun t ↦ ?_
  have hY : AEMeasurable (tokenAt C₂ t) P := (measurable_pi_apply t).comp_aemeasurable h₂
  have hZ : AEMeasurable (tokenStrictPrefix C₂ t) P :=
    AEMeasurable.of_eval fun s ↦
      (measurable_pi_apply (⟨s.val, s.isLt.trans t.isLt⟩ : Fin T₂)).comp_aemeasurable h₂
  have hX : AEMeasurable (tokenCausalPrefix C₁ t.val) P :=
    AEMeasurable.of_eval fun s ↦ (measurable_pi_apply s.1).comp_aemeasurable h₁
  let Y : Ω → V₂ := tokenAt C₂ t
  let Z : Ω → (Fin t.val → V₂) := tokenStrictPrefix C₂ t
  let X : Ω → ({s : Fin T₁ // s.val ≤ t.val} → V₁) := tokenCausalPrefix C₁ t.val
  let ZX : Ω → (Fin t.val → V₂) × ({s : Fin T₁ // s.val ≤ t.val} → V₁) := fun ω ↦ (Z ω, X ω)
  let W₂ : Ω → V₂ × (Fin t.val → V₂) := fun ω ↦ (Y ω, Z ω)
  let W₃ : Ω → V₂ × ((Fin t.val → V₂) × ({s : Fin T₁ // s.val ≤ t.val} → V₁)) :=
    fun ω ↦ (Y ω, ZX ω)
  have hpos₂ : ∀ᵐ ω ∂P, 0 < (P.map W₂).real {W₂ ω} :=
    ae_measureReal_map_singleton_pos (hY.prodMk hZ)
  have hpos₃ : ∀ᵐ ω ∂P, 0 < (P.map W₃).real {W₃ ω} :=
    ae_measureReal_map_singleton_pos (hY.prodMk (hZ.prodMk hX))
  have hsnd₂ : (P.map W₂).snd = P.map Z := Measure.snd_map_prodMk₀ hY hZ
  have hsnd₃ : (P.map W₃).snd = P.map ZX := Measure.snd_map_prodMk₀ hY (hZ.prodMk hX)
  refine (hpos₃.and hpos₂).mono fun ω ⟨hω₃, hω₂⟩ ↦ ?_
  have hZ_le : (P.map W₂).real {W₂ ω} ≤ (P.map Z).real {Z ω} := by
    rw [← hsnd₂, Measure.real, Measure.real, Measure.snd_apply (measurableSet_singleton (Z ω))]
    exact ENNReal.toReal_mono (measure_ne_top _ _)
      (measure_mono (Set.singleton_subset_iff.2 rfl))
  have hZX_le : (P.map W₃).real {W₃ ω} ≤ (P.map ZX).real {ZX ω} := by
    rw [← hsnd₃, Measure.real, Measure.real, Measure.snd_apply (measurableSet_singleton (ZX ω))]
    exact ENNReal.toReal_mono (measure_ne_top _ _)
      (measure_mono (Set.singleton_subset_iff.2 rfl))
  have hZ_pos : 0 < (P.map Z).real {Z ω} := hω₂.trans_le hZ_le
  have hZX_pos : 0 < (P.map ZX).real {ZX ω} := hω₃.trans_le hZX_le
  refine ⟨?_, ?_⟩
  · rw [refTokenCondProbGiven_def]
    exact div_pos hω₃ hZX_pos
  · rw [refTokenCondProb_def]
    exact div_pos hω₂ hZ_pos

private lemma avg_perTokenLogRatio_sub_le_two_mul_at {Ω V₁ V₂ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace V₁] [MeasurableSpace V₂] {T₁ T₂ : ℕ} [NeZero T₂]
    {pCond : (t : Fin T₂) → (Fin t.val → V₂) → V₂ → ℝ}
    {pCondGiven :
      (t : Fin T₂) → (Fin t.val → V₂) → ({s : Fin T₁ // s.val ≤ t.val} → V₁) → V₂ → ℝ}
    {C₁ : Ω → (Fin T₁ → V₁)} {C₂ : Ω → (Fin T₂ → V₂)} {P : Measure Ω} {ε : ℝ}
    (hA1Given : ∀ (t : Fin T₂) (yPrev : Fin t.val → V₂)
      (xPrefix : {s : Fin T₁ // s.val ≤ t.val} → V₁) (y : V₂),
      0 < refTokenCondProbGiven C₁ C₂ P t yPrev xPrefix y →
        0 < pCondGiven t yPrev xPrefix y ∧
          |Real.log (pCondGiven t yPrev xPrefix y) -
            Real.log (refTokenCondProbGiven C₁ C₂ P t yPrev xPrefix y)| ≤ ε)
    (hA1Uncond : ∀ (t : Fin T₂) (yPrev : Fin t.val → V₂) (y : V₂),
      0 < refTokenCondProb C₂ P t yPrev y →
        0 < pCond t yPrev y ∧
          |Real.log (pCond t yPrev y) - Real.log (refTokenCondProb C₂ P t yPrev y)| ≤ ε)
    {ω : Ω}
    (hpos : ∀ t : Fin T₂,
      0 < refTokenCondProbGiven C₁ C₂ P t (tokenStrictPrefix C₂ t ω)
          (tokenCausalPrefix C₁ t.val ω) (tokenAt C₂ t ω) ∧
        0 < refTokenCondProb C₂ P t (tokenStrictPrefix C₂ t ω) (tokenAt C₂ t ω)) :
    |empiricalPredictiveness pCond pCondGiven (C₁ ω) (C₂ ω) -
      (T₂ : ℝ)⁻¹ * ∑ t : Fin T₂, refPerTokenLogRatio C₁ C₂ P t ω| ≤ 2 * ε := by
  have hT_pos : (0 : ℝ) < (T₂ : ℝ) := Nat.cast_pos.2 (NeZero.pos T₂)
  rw [empiricalPredictiveness_eq_avg_perTokenLogRatio, ← mul_sub,
    abs_mul, abs_of_pos (inv_pos.2 hT_pos), ← Finset.sum_sub_distrib]
  have hsum :
      |∑ t : Fin T₂,
          (perTokenLogRatio pCond pCondGiven (C₁ ω) (C₂ ω) t -
            refPerTokenLogRatio C₁ C₂ P t ω)| ≤
        (T₂ : ℝ) * (2 * ε) := by
    calc
      |∑ t : Fin T₂,
          (perTokenLogRatio pCond pCondGiven (C₁ ω) (C₂ ω) t -
            refPerTokenLogRatio C₁ C₂ P t ω)|
          ≤ ∑ t : Fin T₂,
              |perTokenLogRatio pCond pCondGiven (C₁ ω) (C₂ ω) t -
                refPerTokenLogRatio C₁ C₂ P t ω| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _t : Fin T₂, (2 * ε) := by
          refine Finset.sum_le_sum fun t _ ↦ ?_
          obtain ⟨hpSG_pos, hpSU_pos⟩ := hpos t
          obtain ⟨hpG_pos, hGiven⟩ := hA1Given t (tokenStrictPrefix C₂ t ω)
            (tokenCausalPrefix C₁ t.val ω) (tokenAt C₂ t ω) hpSG_pos
          obtain ⟨hpU_pos, hUncond⟩ :=
            hA1Uncond t (tokenStrictPrefix C₂ t ω) (tokenAt C₂ t ω) hpSU_pos
          exact perTokenLogRatio_sub_le_two_mul
            (pCond := pCond) (pCondGiven := pCondGiven)
            (pStarCond := refTokenCondProb C₂ P)
            (pStarCondGiven := refTokenCondProbGiven C₁ C₂ P)
            (x := C₁ ω) (y := C₂ ω) (t := t) (ε := ε)
            hpG_pos hpSG_pos hpU_pos hpSU_pos hGiven hUncond
      _ = (T₂ : ℝ) * (2 * ε) := by simp [nsmul_eq_mul]
  calc
    (T₂ : ℝ)⁻¹ *
        |∑ t : Fin T₂,
            (perTokenLogRatio pCond pCondGiven (C₁ ω) (C₂ ω) t -
              refPerTokenLogRatio C₁ C₂ P t ω)|
        ≤ (T₂ : ℝ)⁻¹ * ((T₂ : ℝ) * (2 * ε)) :=
          mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 hT_pos.le)
    _ = 2 * ε := inv_mul_cancel_left₀ hT_pos.ne' _

/-- **Deterministic approximation-error bound (Appendix A.2 part (A), `main.tex` L555–557)**:
under support-guarded Assumption (A1) with uniform log-likelihood error $\varepsilon$,
$P$-almost surely,
$$\left|\hat{w}_{i \to j} - \frac{1}{T_j} \sum_{t=1}^{T_j} s_t^\star\right| \le 2\varepsilon.$$ -/
theorem avg_perTokenLogRatio_sub_le_two_mul {Ω V₁ V₂ : Type*} [MeasurableSpace Ω]
    [Finite V₁] [Finite V₂]
    [MeasurableSpace V₁] [MeasurableSingletonClass V₁]
    [MeasurableSpace V₂] [MeasurableSingletonClass V₂] {T₁ T₂ : ℕ} [NeZero T₂]
    {pCond : (t : Fin T₂) → (Fin t.val → V₂) → V₂ → ℝ}
    {pCondGiven :
      (t : Fin T₂) → (Fin t.val → V₂) → ({s : Fin T₁ // s.val ≤ t.val} → V₁) → V₂ → ℝ}
    {C₁ : Ω → (Fin T₁ → V₁)} {C₂ : Ω → (Fin T₂ → V₂)} {P : Measure Ω} [IsProbabilityMeasure P]
    (h₁ : AEMeasurable C₁ P) (h₂ : AEMeasurable C₂ P) {ε : ℝ}
    (hA1Given : ∀ (t : Fin T₂) (yPrev : Fin t.val → V₂)
      (xPrefix : {s : Fin T₁ // s.val ≤ t.val} → V₁) (y : V₂),
      0 < refTokenCondProbGiven C₁ C₂ P t yPrev xPrefix y →
        0 < pCondGiven t yPrev xPrefix y ∧
          |Real.log (pCondGiven t yPrev xPrefix y) -
            Real.log (refTokenCondProbGiven C₁ C₂ P t yPrev xPrefix y)| ≤ ε)
    (hA1Uncond : ∀ (t : Fin T₂) (yPrev : Fin t.val → V₂) (y : V₂),
      0 < refTokenCondProb C₂ P t yPrev y →
        0 < pCond t yPrev y ∧
          |Real.log (pCond t yPrev y) - Real.log (refTokenCondProb C₂ P t yPrev y)| ≤ ε) :
    ∀ᵐ ω ∂P,
      |empiricalPredictiveness pCond pCondGiven (C₁ ω) (C₂ ω) -
        (T₂ : ℝ)⁻¹ * ∑ t : Fin T₂, refPerTokenLogRatio C₁ C₂ P t ω| ≤ 2 * ε :=
  (ae_refTokenCondProb_pos h₁ h₂).mono fun _ hpos ↦
    avg_perTokenLogRatio_sub_le_two_mul_at hA1Given hA1Uncond hpos

/-- **Context-window truncation extension (`main.tex` L588)**:
under support-guarded Assumption (A1) with finite-window truncation slack $\delta_{\mathrm{trunc}}$,
the approximation bias is $P$-almost surely bounded by $2\varepsilon + \delta_{\mathrm{trunc}}$. -/
theorem avg_perTokenLogRatio_sub_le_two_mul_add_trunc {Ω V₁ V₂ : Type*} [MeasurableSpace Ω]
    [Finite V₁] [Finite V₂]
    [MeasurableSpace V₁] [MeasurableSingletonClass V₁]
    [MeasurableSpace V₂] [MeasurableSingletonClass V₂] {T₁ T₂ : ℕ} [NeZero T₂]
    {pCond : (t : Fin T₂) → (Fin t.val → V₂) → V₂ → ℝ}
    {pCondGiven :
      (t : Fin T₂) → (Fin t.val → V₂) → ({s : Fin T₁ // s.val ≤ t.val} → V₁) → V₂ → ℝ}
    {C₁ : Ω → (Fin T₁ → V₁)} {C₂ : Ω → (Fin T₂ → V₂)} {P : Measure Ω} [IsProbabilityMeasure P]
    (h₁ : AEMeasurable C₁ P) (h₂ : AEMeasurable C₂ P) {ε δ_trunc : ℝ}
    (hA1Given : ∀ (t : Fin T₂) (yPrev : Fin t.val → V₂)
      (xPrefix : {s : Fin T₁ // s.val ≤ t.val} → V₁) (y : V₂),
      0 < refTokenCondProbGiven C₁ C₂ P t yPrev xPrefix y →
        0 < pCondGiven t yPrev xPrefix y ∧
          |Real.log (pCondGiven t yPrev xPrefix y) -
            Real.log (refTokenCondProbGiven C₁ C₂ P t yPrev xPrefix y)| ≤ ε + δ_trunc / 2)
    (hA1Uncond : ∀ (t : Fin T₂) (yPrev : Fin t.val → V₂) (y : V₂),
      0 < refTokenCondProb C₂ P t yPrev y →
        0 < pCond t yPrev y ∧
          |Real.log (pCond t yPrev y) - Real.log (refTokenCondProb C₂ P t yPrev y)| ≤
            ε + δ_trunc / 2) :
    ∀ᵐ ω ∂P,
      |empiricalPredictiveness pCond pCondGiven (C₁ ω) (C₂ ω) -
        (T₂ : ℝ)⁻¹ * ∑ t : Fin T₂, refPerTokenLogRatio C₁ C₂ P t ω| ≤ 2 * ε + δ_trunc :=
  (avg_perTokenLogRatio_sub_le_two_mul h₁ h₂ hA1Given hA1Uncond).mono fun _ h ↦ by linarith

/-- **Appendix A.2 `2ε` consistency bound (Tail form, `main.tex` L581–585)**:
pointwise triangle-inequality derivation without probability normalization under support-guarded
Assumption (A1), using `HasSubgaussianMGF` / `HasCondSubgaussianMGF` for the unconditionally
centered reference differences $\xi_t = s_t^\star - \mathbb{E}_P[s_t^\star]$ of variance proxy
$\sigma^2$, yielding for every $u \ge 0$,
$$P\left(\left|\hat{w}_{i \to j} - \frac{1}{T_j} \mathrm{DI}_{i \to j}\right| \ge
2\varepsilon + u\right) \le 2\exp\!\left(-\frac{T_j u^2}{2\sigma^2}\right).$$
Applying Azuma–Hoeffding (`HasCondSubgaussianMGF`) to $\xi_t = s_t^\star - \mathbb{E}_P[s_t^\star]$
imposes the conditional-mean constancy condition
$\mathbb{E}_P[s_t^\star \mid \mathcal{F}_{t-1}] = \mathbb{E}_P[s_t^\star]$ a.s., which is
stronger than bare `(A1)+(A2)` when $T_j \ge 2$. -/
theorem estimator_consistency_tail_two_eps {Ω V₁ V₂ : Type*} {mΩ : MeasurableSpace Ω}
    [StandardBorelSpace Ω] [Fintype V₁] [Fintype V₂]
    [MeasurableSpace V₁] [MeasurableSingletonClass V₁]
    [MeasurableSpace V₂] [MeasurableSingletonClass V₂] {T₁ T₂ : ℕ} [NeZero T₂]
    {pCond : (t : Fin T₂) → (Fin t.val → V₂) → V₂ → ℝ}
    {pCondGiven :
      (t : Fin T₂) → (Fin t.val → V₂) → ({s : Fin T₁ // s.val ≤ t.val} → V₁) → V₂ → ℝ}
    {C₁ : Ω → (Fin T₁ → V₁)} {C₂ : Ω → (Fin T₂ → V₂)} {P : Measure Ω} [IsProbabilityMeasure P]
    (h₁ : AEMeasurable C₁ P) (h₂ : AEMeasurable C₂ P)
    {ε : ℝ}
    (hA1Given : ∀ (t : Fin T₂) (yPrev : Fin t.val → V₂)
      (xPrefix : {s : Fin T₁ // s.val ≤ t.val} → V₁) (y : V₂),
      0 < refTokenCondProbGiven C₁ C₂ P t yPrev xPrefix y →
        0 < pCondGiven t yPrev xPrefix y ∧
          |Real.log (pCondGiven t yPrev xPrefix y) -
            Real.log (refTokenCondProbGiven C₁ C₂ P t yPrev xPrefix y)| ≤ ε)
    (hA1Uncond : ∀ (t : Fin T₂) (yPrev : Fin t.val → V₂) (y : V₂),
      0 < refTokenCondProb C₂ P t yPrev y →
        0 < pCond t yPrev y ∧
          |Real.log (pCond t yPrev y) - Real.log (refTokenCondProb C₂ P t yPrev y)| ≤ ε)
    {ℱ : Filtration ℕ mΩ} {σSq : ℝ≥0} {ξ : ℕ → Ω → ℝ}
    (hξ : ∀ (k : ℕ) (hk : k < T₂) (ω : Ω),
      ξ k ω = refPerTokenLogRatio C₁ C₂ P ⟨k, hk⟩ ω -
        ∫ ω', refPerTokenLogRatio C₁ C₂ P ⟨k, hk⟩ ω' ∂P)
    (h_adapted : StronglyAdapted ℱ ξ)
    (h0 : HasSubgaussianMGF (ξ 0) σSq P)
    (h_subG : ∀ k < T₂ - 1, HasCondSubgaussianMGF (ℱ k) (ℱ.le k) (ξ (k + 1)) σSq P)
    {u : ℝ} (hu : 0 ≤ u) :
    P.real {ω | 2 * ε + u ≤
      |empiricalPredictiveness pCond pCondGiven (C₁ ω) (C₂ ω) -
        (T₂ : ℝ)⁻¹ * directedInfo C₁ C₂ P|} ≤
      2 * Real.exp (-(T₂ : ℝ) * u ^ 2 / (2 * (σSq : ℝ))) := by
  have hae := avg_perTokenLogRatio_sub_le_two_mul h₁ h₂ hA1Given hA1Uncond
  have hsub :
      {ω | 2 * ε + u ≤
        |empiricalPredictiveness pCond pCondGiven (C₁ ω) (C₂ ω) -
          (T₂ : ℝ)⁻¹ * directedInfo C₁ C₂ P|} ≤ᵐ[P]
        {ω | u ≤ |(T₂ : ℝ)⁻¹ * ∑ k ∈ Finset.range T₂, ξ k ω|} :=
    hae.mono fun ω happrox hω ↦ by
      simp only [Set.mem_ofPred_eq] at hω ⊢
      rw [avg_centered_refPerTokenLogRatio_eq h₁ h₂ hξ]
      have htri := abs_sub_le
        (empiricalPredictiveness pCond pCondGiven (C₁ ω) (C₂ ω))
        ((T₂ : ℝ)⁻¹ * ∑ t : Fin T₂, refPerTokenLogRatio C₁ C₂ P t ω)
        ((T₂ : ℝ)⁻¹ * directedInfo C₁ C₂ P)
      linarith
  exact (ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae hsub)).trans
    (twoSided_azumaHoeffding_subgaussian h_adapted h0 h_subG (NeZero.pos T₂) hu)

/-- **Appendix A.2 `2ε` consistency bound (High-probability form, `main.tex` L583–585)**:
under support-guarded Assumption (A1) and `HasSubgaussianMGF` / `HasCondSubgaussianMGF` for the
unconditionally centered reference differences $\xi_t = s_t^\star - \mathbb{E}_P[s_t^\star]$
with variance proxy $\sigma^2 > 0$, for any $\delta \in (0, 1)$, with probability at least
$1 - \delta$,
$$\left|\hat{w}_{i \to j} - \frac{1}{T_j} \mathrm{DI}_{i \to j}\right| \le
2\varepsilon + \sigma \sqrt{\frac{2\log(2/\delta)}{T_j}}.$$
Applying Azuma–Hoeffding (`HasCondSubgaussianMGF`) to $\xi_t = s_t^\star - \mathbb{E}_P[s_t^\star]$
imposes the conditional-mean constancy condition
$\mathbb{E}_P[s_t^\star \mid \mathcal{F}_{t-1}] = \mathbb{E}_P[s_t^\star]$ a.s., which is
stronger than bare `(A1)+(A2)` when $T_j \ge 2$. -/
theorem estimator_consistency_high_prob_two_eps {Ω V₁ V₂ : Type*} {mΩ : MeasurableSpace Ω}
    [StandardBorelSpace Ω] [Fintype V₁] [Fintype V₂]
    [MeasurableSpace V₁] [MeasurableSingletonClass V₁]
    [MeasurableSpace V₂] [MeasurableSingletonClass V₂] {T₁ T₂ : ℕ} [NeZero T₂]
    {pCond : (t : Fin T₂) → (Fin t.val → V₂) → V₂ → ℝ}
    {pCondGiven :
      (t : Fin T₂) → (Fin t.val → V₂) → ({s : Fin T₁ // s.val ≤ t.val} → V₁) → V₂ → ℝ}
    {C₁ : Ω → (Fin T₁ → V₁)} {C₂ : Ω → (Fin T₂ → V₂)} {P : Measure Ω} [IsProbabilityMeasure P]
    (h₁ : AEMeasurable C₁ P) (h₂ : AEMeasurable C₂ P)
    {ε : ℝ}
    (hA1Given : ∀ (t : Fin T₂) (yPrev : Fin t.val → V₂)
      (xPrefix : {s : Fin T₁ // s.val ≤ t.val} → V₁) (y : V₂),
      0 < refTokenCondProbGiven C₁ C₂ P t yPrev xPrefix y →
        0 < pCondGiven t yPrev xPrefix y ∧
          |Real.log (pCondGiven t yPrev xPrefix y) -
            Real.log (refTokenCondProbGiven C₁ C₂ P t yPrev xPrefix y)| ≤ ε)
    (hA1Uncond : ∀ (t : Fin T₂) (yPrev : Fin t.val → V₂) (y : V₂),
      0 < refTokenCondProb C₂ P t yPrev y →
        0 < pCond t yPrev y ∧
          |Real.log (pCond t yPrev y) - Real.log (refTokenCondProb C₂ P t yPrev y)| ≤ ε)
    {ℱ : Filtration ℕ mΩ} {σSq : ℝ≥0} (hσ : 0 < (σSq : ℝ)) {ξ : ℕ → Ω → ℝ}
    (hξ : ∀ (k : ℕ) (hk : k < T₂) (ω : Ω),
      ξ k ω = refPerTokenLogRatio C₁ C₂ P ⟨k, hk⟩ ω -
        ∫ ω', refPerTokenLogRatio C₁ C₂ P ⟨k, hk⟩ ω' ∂P)
    (h_adapted : StronglyAdapted ℱ ξ)
    (h0 : HasSubgaussianMGF (ξ 0) σSq P)
    (h_subG : ∀ k < T₂ - 1, HasCondSubgaussianMGF (ℱ k) (ℱ.le k) (ξ (k + 1)) σSq P)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    1 - δ ≤ P.real {ω |
      |empiricalPredictiveness pCond pCondGiven (C₁ ω) (C₂ ω) -
        (T₂ : ℝ)⁻¹ * directedInfo C₁ C₂ P| ≤
      2 * ε + Real.sqrt (2 * (σSq : ℝ) * Real.log (2 / δ) / (T₂ : ℝ))} := by
  have hae := avg_perTokenLogRatio_sub_le_two_mul h₁ h₂ hA1Given hA1Uncond
  have hsub :
      {ω | |(T₂ : ℝ)⁻¹ * ∑ k ∈ Finset.range T₂, ξ k ω| <
        Real.sqrt (2 * (σSq : ℝ) * Real.log (2 / δ) / (T₂ : ℝ))} ≤ᵐ[P]
      {ω | |empiricalPredictiveness pCond pCondGiven (C₁ ω) (C₂ ω) -
        (T₂ : ℝ)⁻¹ * directedInfo C₁ C₂ P| ≤
        2 * ε + Real.sqrt (2 * (σSq : ℝ) * Real.log (2 / δ) / (T₂ : ℝ))} :=
    hae.mono fun ω happrox hω ↦ by
      simp only [Set.mem_ofPred_eq] at hω ⊢
      rw [avg_centered_refPerTokenLogRatio_eq h₁ h₂ hξ] at hω
      have htri := abs_sub_le
        (empiricalPredictiveness pCond pCondGiven (C₁ ω) (C₂ ω))
        ((T₂ : ℝ)⁻¹ * ∑ t : Fin T₂, refPerTokenLogRatio C₁ C₂ P t ω)
        ((T₂ : ℝ)⁻¹ * directedInfo C₁ C₂ P)
      linarith
  exact (sampleComplexity_azumaHoeffding_subgaussian hσ h_adapted h0 h_subG (NeZero.pos T₂)
    hδ0 hδ1).trans (ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae hsub))

end EstimatorConsistency

end Papers.arxiv_2510_00079
