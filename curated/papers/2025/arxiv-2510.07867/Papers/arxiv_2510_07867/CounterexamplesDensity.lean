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

public import Papers.arxiv_2510_07867.Defs
public import Papers.arxiv_2510_07867.HeavyTails
public import Papers.arxiv_2510_07867.LowerBoundsCore
public import Papers.arxiv_2510_07867.LowerBoundsCdf
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Counterexample for Unbounded Standardized Density in `P_SG^3` (Erratum E6)

This module constructs the uniform bimodal mixture counterexample `bimodalUniform` on `Measure ℝ`
demonstrating the necessity of the standardized Lebesgue density bound `M > 0` in Definition 4.1
and Theorem 4.3 (`paper.tex:437-455`) of Xabier de Juan and Santiago Mazuelas, *"On the Optimality
of the Median-of-Means Estimator under Adversarial Contamination"* (`arXiv:2510.07867v1`, NeurIPS
2025).

## Main declarations

- `Papers.«arxiv-2510.07867».bimodalUniform`: uniform bimodal mixture
  `(1 / 2) Unif(-1 - η, -1 + η) + (1 / 2) Unif(1 - η, 1 + η)`.
- `Papers.«arxiv-2510.07867».bimodalUniform_mem_unguarded_class`: membership in
  `MemSubGaussianClass 2`, absolute continuity, bounded standard deviation, symmetry, and matching
  of the first three standardized moments with `gaussianReal 0 1` for all `η ∈ (0, 1]`.
- `Papers.«arxiv-2510.07867».bimodalUniform_not_le_smul_volume`: failure of any uniform density
  bound `M > 0` as `η → 0`.
- `Papers.«arxiv-2510.07867».normalApproxGap_bimodalUniform_ge`,
  `Papers.«arxiv-2510.07867».counterexample_johnston_rate_without_density_bound`: failure of
  Johnston's `O(m^{-1})` (`s = 3`) normal-approximation rate without a standardized density bound.
- `Papers.«arxiv-2510.07867».counterexample_thm43_without_density_bound`: Erratum E6
  (`paper.tex:437-455`), showing no universal `(C, α_max)` satisfy Theorem 4.3's `α^{3/4}` rate
  without a standardized density bound.
-/

public section

namespace Papers.arxiv_2510_07867

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

private lemma isDisjointBlockFamily_chunks {k n : ℕ} :
    let m := n / k
    IsDisjointBlockFamily (fun i : Fin k ↦ Finset.univ.image fun l : Fin m ↦
      ⟨i.1 * m + l.1, (by nlinarith [i.2, l.2] : i.1 * m + l.1 < k * m).trans_le
        (Nat.mul_div_le n k)⟩) := by
  refine ⟨fun i₁ i₂ hne ↦ Finset.disjoint_left.mpr fun j hj₁ hj₂ ↦ ?_, fun i ↦ ?_⟩
  · rcases Finset.mem_image.mp hj₁ with ⟨l₁, _, rfl⟩
    rcases Finset.mem_image.mp hj₂ with ⟨l₂, _, h⟩; have := Fin.mk.inj h
    exact hne (Fin.ext (le_antisymm (by nlinarith [l₁.2, l₂.2]) (by nlinarith [l₁.2, l₂.2])))
  · rw [Finset.card_image_of_injective _ (fun _ _ h ↦ Fin.ext (by have := Fin.mk.inj h; omega)),
      Finset.card_univ, Fintype.card_fin]

/-! ### Erratum E6: Unbounded Standardized Density in `P_SG^3` (`paper.tex:437-455`) -/

/-- Uniform bimodal mixture `p_η = (1 / 2) Unif(-1 - η, -1 + η) + (1 / 2) Unif(1 - η, 1 + η)`,
which has finite variance, belongs uniformly to `MemSubGaussianClass 2`, is absolutely continuous
with respect to Lebesgue measure, and matches the first three moments of `N(0, 1)`, yet has
standardized Lebesgue density blowing up like `1 / (4 η)` as `η → 0`. -/
noncomputable def bimodalUniform (η : ℝ) : Measure ℝ :=
  (1 / 2 : ℝ≥0∞) • TauCeti.Probability.uniformMeasure (-1 - η) (-1 + η) +
    (1 / 2 : ℝ≥0∞) • TauCeti.Probability.uniformMeasure (1 - η) (1 + η)

/-- Definitional unfolding lemma for `bimodalUniform`. -/
lemma bimodalUniform_def (η : ℝ) :
    bimodalUniform η =
      (1 / 2 : ℝ≥0∞) • TauCeti.Probability.uniformMeasure (-1 - η) (-1 + η) +
        (1 / 2 : ℝ≥0∞) • TauCeti.Probability.uniformMeasure (1 - η) (1 + η) := by rfl

private lemma bimodalUniform_isProb {η : ℝ} (hη : 0 < η) :
    IsProbabilityMeasure (bimodalUniform η) := by
  have _ := TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by linarith : -1 - η < -1 + η)
  have _ := TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by linarith : 1 - η < 1 + η)
  refine ⟨by rw [bimodalUniform_def, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    measure_univ, measure_univ, mul_one, ENNReal.add_halves]⟩

private lemma bimodalUniform_integral {η : ℝ} {f : ℝ → ℝ} (hf : Continuous f) :
    Integrable f (bimodalUniform η) ∧
      ∫ x : ℝ, f x ∂bimodalUniform η =
        (1 / 2 : ℝ) * ∫ x : ℝ, f x ∂TauCeti.Probability.uniformMeasure (-1 - η) (-1 + η) +
          (1 / 2 : ℝ) * ∫ x : ℝ, f x ∂TauCeti.Probability.uniformMeasure (1 - η) (1 + η) := by
  have h1 := (TauCeti.Probability.integrable_uniformMeasure (a := -1 - η) (b := -1 + η)
    (hf.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)).smul_measure
    (by norm_num : (1 / 2 : ℝ≥0∞) ≠ ⊤)
  have h2 := (TauCeti.Probability.integrable_uniformMeasure (a := 1 - η) (b := 1 + η)
    (hf.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)).smul_measure
    (by norm_num : (1 / 2 : ℝ≥0∞) ≠ ⊤)
  refine ⟨by rw [bimodalUniform_def]; exact h1.add_measure h2, ?_⟩
  rw [bimodalUniform_def, integral_add_measure h1 h2, integral_smul_measure, integral_smul_measure]
  simp [ENNReal.toReal_inv]

private lemma uniformMeasure_neg_map {a b : ℝ} :
    (TauCeti.Probability.uniformMeasure a b).map Neg.neg =
      TauCeti.Probability.uniformMeasure (-b) (-a) := by
  ext s hs
  rw [Measure.map_apply measurable_neg hs, TauCeti.Probability.uniformMeasure_apply,
    TauCeti.Probability.uniformMeasure_apply, show -a - -b = b - a by ring]; congr 1
  have hpre : (Neg.neg ⁻¹' s ∩ Set.Ioc a b) =ᵐ[volume] Neg.neg ⁻¹' (s ∩ Set.Ioc (-b) (-a)) := by
    refine ae_iff.mpr (measure_mono_null (fun x hx ↦ ?_)
      (measure_union_null (measure_singleton a) (measure_singleton b)))
    by_cases hxa : x = a
    · exact Or.inl hxa
    · by_cases hxb : x = b
      · exact Or.inr hxb
      · exfalso; apply hx; exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1,
          lt_of_le_of_ne (by linarith) (fun h ↦ hxb (by linarith)), by linarith⟩,
          fun ⟨h1, h2, h3⟩ ↦ ⟨h1, lt_of_le_of_ne (by linarith) (Ne.symm hxa), by linarith⟩⟩
  rw [measure_congr hpre, (Measure.measurePreserving_neg volume).measure_preimage
    (hs.inter measurableSet_Ioc).nullMeasurableSet]

private lemma bimodalUniform_map_neg {η : ℝ} :
    (bimodalUniform η).map Neg.neg = bimodalUniform η := by
  ext s hs
  simp only [bimodalUniform_def, Measure.map_apply measurable_neg hs, add_apply, smul_apply,
    smul_eq_mul]
  rw [← Measure.map_apply measurable_neg hs, uniformMeasure_neg_map,
    ← Measure.map_apply measurable_neg hs, uniformMeasure_neg_map,
    show -(-1 + η) = 1 - η by ring, show -(-1 - η) = 1 + η by ring,
    show -(1 + η) = -1 - η by ring, show -(1 - η) = -1 + η by ring, add_comm]

private lemma bimodalUniform_moments {η : ℝ} (hη0 : 0 < η) :
    distMean (bimodalUniform η) = 0 ∧
      distStdDev (bimodalUniform η) = Real.sqrt (1 + η ^ 2 / 3) ∧
      (∫ x : ℝ, x ^ 2 ∂bimodalUniform η) = 1 + η ^ 2 / 3 ∧
      (∫ x : ℝ, x ^ 3 ∂bimodalUniform η) = 0 := by
  have _ := bimodalUniform_isProb hη0
  have hmean : distMean (bimodalUniform η) = 0 := by
    rw [distMean_def, (bimodalUniform_integral (η := η) (f := fun x : ℝ ↦ x) continuous_id).2,
      TauCeti.Probability.integral_id_uniformMeasure (by linarith),
      TauCeti.Probability.integral_id_uniformMeasure (by linarith)]; ring
  have hmom2_u (a b : ℝ) (hab : a < b) :
      ∫ x : ℝ, x ^ 2 ∂TauCeti.Probability.uniformMeasure a b = (a ^ 2 + a * b + b ^ 2) / 3 := by
    rw [TauCeti.Probability.integral_uniformMeasure hab.le, smul_eq_mul, integral_pow]
    have hba : b - a ≠ 0 := by linarith
    field_simp [hba]; ring
  have hmom2 : ∫ x : ℝ, x ^ 2 ∂bimodalUniform η = 1 + η ^ 2 / 3 := by
    rw [(bimodalUniform_integral (η := η) (f := fun x : ℝ ↦ x ^ 2) (continuous_pow 2)).2,
      hmom2_u (-1 - η) (-1 + η) (by linarith), hmom2_u (1 - η) (1 + η) (by linarith)]; ring
  have hstd : distStdDev (bimodalUniform η) = Real.sqrt (1 + η ^ 2 / 3) := by
    have hm2 : MemLp (id : ℝ → ℝ) 2 (bimodalUniform η) :=
      (memLp_two_iff_integrable_sq aestronglyMeasurable_id).mpr
        (bimodalUniform_integral (η := η) (f := fun x : ℝ ↦ x ^ 2) (continuous_pow 2)).1
    rw [distStdDev_def, variance_eq_integral hm2.aemeasurable]
    change Real.sqrt (∫ x : ℝ, (x - ∫ y : ℝ, y ∂bimodalUniform η) ^ 2 ∂bimodalUniform η) = _
    rw [← distMean_def, hmean]; simpa [sub_zero] using congrArg Real.sqrt hmom2
  have hmom3 : ∫ x : ℝ, x ^ 3 ∂bimodalUniform η = 0 := by
    have h3 : (∫ x : ℝ, x ^ 3 ∂bimodalUniform η) = -(∫ x : ℝ, x ^ 3 ∂bimodalUniform η) := by
      conv_lhs => rw [← bimodalUniform_map_neg]
      rw [integral_map measurable_neg.aemeasurable (by fun_prop)]
      simp_rw [show ∀ x : ℝ, (-x) ^ 3 = -(x ^ 3) from fun _ ↦ by ring]; exact integral_neg _
    linarith
  exact ⟨hmean, hstd, hmom2, hmom3⟩

/-- For every `η ∈ (0, 1]`, `bimodalUniform η` is absolutely continuous with respect to Lebesgue
measure, belongs uniformly to `MemSubGaussianClass 2`, has `1 ≤ distStdDev ≤ 2` (and `≤ 11/10`
for `η ≤ 1 / 4`), is symmetric around `distMean = 0`, and matches the first three moments of
`gaussianReal 0 1`. -/
theorem bimodalUniform_mem_unguarded_class {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1) :
    IsProbabilityMeasure (bimodalUniform η) ∧ bimodalUniform η ≪ volume ∧
      MemSubGaussianClass 2 (bimodalUniform η) ∧ distMean (bimodalUniform η) = 0 ∧
      1 ≤ distStdDev (bimodalUniform η) ∧ distStdDev (bimodalUniform η) ≤ 2 ∧
      (η ≤ 1 / 4 → distStdDev (bimodalUniform η) ≤ 11 / 10) ∧
      IsMeanSymmetric (bimodalUniform η) ∧
      ∀ j : ℕ, 1 ≤ j → j ≤ 3 →
        (∫ x : ℝ, ((x - distMean (bimodalUniform η)) / distStdDev (bimodalUniform η)) ^ j
          ∂bimodalUniform η) = ∫ z : ℝ, z ^ j ∂gaussianReal 0 1 := by
  have _ := bimodalUniform_isProb hη0
  obtain ⟨hmean, hstd, hmom2, hmom3⟩ := bimodalUniform_moments hη0
  have hσ1 : 1 ≤ distStdDev (bimodalUniform η) := by
    rw [hstd]; exact Real.sqrt_one.symm.trans_le (Real.sqrt_le_sqrt (by linarith [sq_nonneg η]))
  have hσ2 : distStdDev (bimodalUniform η) ≤ 2 := by
    rw [hstd, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]; exact Real.sqrt_le_sqrt (by nlinarith)
  have hσ11 (hη4 : η ≤ 1 / 4) : distStdDev (bimodalUniform η) ≤ 11 / 10 := by
    have hη2 : η ^ 2 ≤ 1 / 16 := by nlinarith only [hη0, hη4]
    rw [hstd, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 11 / 10)]
    exact Real.sqrt_le_sqrt (by linarith only [hη2])
  have hac : bimodalUniform η ≪ volume := fun S hS ↦ by
    rw [bimodalUniform_def, add_apply, smul_apply, smul_apply,
      TauCeti.Probability.uniformMeasure_apply, TauCeti.Probability.uniformMeasure_apply,
      measure_mono_null Set.inter_subset_left hS, measure_mono_null Set.inter_subset_left hS]
    simp
  have hae_bd : ∀ᵐ x ∂bimodalUniform η, |x| ≤ 2 := by
    have hnull_Icc : bimodalUniform η (Set.Icc (-2 : ℝ) 2)ᶜ = 0 := by
      rw [bimodalUniform_def, add_apply, smul_apply, smul_apply,
        TauCeti.Probability.uniformMeasure_apply, TauCeti.Probability.uniformMeasure_apply]
      have h1 : (Set.Icc (-2 : ℝ) 2)ᶜ ∩ Set.Ioc (-1 - η) (-1 + η) = ∅ := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_Icc, Set.mem_Ioc,
          Set.mem_empty_iff_false, iff_false]
        rintro ⟨hx1, h2a, h2b⟩; apply hx1; constructor <;> linarith
      have h2 : (Set.Icc (-2 : ℝ) 2)ᶜ ∩ Set.Ioc (1 - η) (1 + η) = ∅ := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_Icc, Set.mem_Ioc,
          Set.mem_empty_iff_false, iff_false]
        rintro ⟨hx1, h2a, h2b⟩; apply hx1; constructor <;> linarith
      simp [h1, h2]
    filter_upwards [ae_iff.mpr hnull_Icc] with x hx; simpa [abs_le] using hx
  have hint_abs (s : ℝ) (hs : 2 ≤ s) : Integrable (fun x : ℝ ↦ |x| ^ s) (bimodalUniform η) :=
    (integrable_const ((2 : ℝ) ^ s)).mono' (by fun_prop) (hae_bd.mono fun x hx ↦ by
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg x) s)]
      exact Real.rpow_le_rpow (abs_nonneg x) hx (by linarith))
  have hsg : MemSubGaussianClass 2 (bimodalUniform η) := by
    refine ⟨⟨inferInstance, by norm_num, hint_abs 2 le_rfl⟩, by norm_num,
      fun s hs ↦ by simpa [hmean] using hint_abs s hs, fun s hs ↦ ?_⟩
    rw [absCentralMoment_def, hmean]; simp only [sub_zero]; have hs_pos : 0 < s := by linarith
    have hmono : ∫ x : ℝ, |x| ^ s ∂bimodalUniform η ≤ (2 : ℝ) ^ s :=
      (integral_mono_ae (hint_abs s hs) (integrable_const _) (hae_bd.mono fun x hx ↦
        Real.rpow_le_rpow (abs_nonneg x) hx hs_pos.le)).trans_eq (by simp)
    have hrpow := Real.rpow_le_rpow (integral_nonneg fun x ↦ Real.rpow_nonneg (abs_nonneg x) s)
      hmono (by positivity : 0 ≤ 1 / s)
    rw [← Real.rpow_mul (by norm_num), mul_one_div_cancel hs_pos.ne', Real.rpow_one] at hrpow
    have hsqrt_s : (1 : ℝ) ≤ Real.sqrt s :=
      Real.sqrt_one.symm.trans_le (Real.sqrt_le_sqrt (by linarith))
    nlinarith
  have hsym : IsMeanSymmetric (bimodalUniform η) := by
    rw [isMeanSymmetric_def, hmean]; simp_rw [sub_zero, Measure.map_id']
    exact bimodalUniform_map_neg.symm
  have hmatch (j : ℕ) (hj1 : 1 ≤ j) (hj3 : j ≤ 3) :
      (∫ x : ℝ, ((x - distMean (bimodalUniform η)) / distStdDev (bimodalUniform η)) ^ j
        ∂bimodalUniform η) = ∫ z : ℝ, z ^ j ∂gaussianReal 0 1 := by
    rw [hmean]; simp_rw [sub_zero, div_pow, div_eq_inv_mul, integral_const_mul]
    interval_cases j
    · simp only [pow_one, integral_id_gaussianReal]; rw [← distMean_def, hmean, mul_zero]
    · rw [hmom2, hstd, Real.sq_sqrt (by linarith [sq_nonneg η]),
        inv_mul_cancel₀ (by linarith [sq_nonneg η]), TauCeti.Probability.integral_sq_gaussianReal]
      simp
    · rw [hmom3, mul_zero]
      simpa [centralMoment, integral_id_gaussianReal] using
        (TauCeti.Probability.centralMoment_id_two_mul_add_one_gaussianReal 0 1 1).symm
  exact ⟨inferInstance, hac, hsg, hmean, hσ1, hσ2, hσ11, hsym, hmatch⟩

/-- For every proposed density bound `M > 0`, taking `η` small enough causes `bimodalUniform η`
and its standardized law to violate `≤ ENNReal.ofReal M • volume`, and hence to exit
`MemMomentMatchedSubGaussianClass 3 c M` for every `c : ℝ`. -/
theorem bimodalUniform_not_le_smul_volume {M : ℝ} (hM : 0 < M) :
    ∃ η ∈ Set.Ioc (0 : ℝ) 1,
      ¬ ((bimodalUniform η).map
          (fun x : ℝ ↦ (x - distMean (bimodalUniform η)) / distStdDev (bimodalUniform η)) ≤
        ENNReal.ofReal M • volume) ∧
      ¬ (bimodalUniform η ≤ ENNReal.ofReal M • volume) ∧
      ∀ c : ℝ, ¬ MemMomentMatchedSubGaussianClass 3 c M (bimodalUniform η) := by
  let η : ℝ := min (1 / 2) (1 / (8 * M))
  have hη0 : 0 < η := lt_min (by norm_num) (by positivity)
  have hη1 : η ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have hMη : 2 * M * η ≤ 1 / 4 := by
    have hmul := mul_le_mul_of_nonneg_left (min_le_right (1 / 2) (1 / (8 * M)))
      (by positivity : 0 ≤ 8 * M)
    rw [mul_one_div_cancel (by positivity)] at hmul; linarith
  obtain ⟨_, _, _, hmean, hσ1, _, _, _, _⟩ := bimodalUniform_mem_unguarded_class hη0 hη1
  let σ := distStdDev (bimodalUniform η); have hσ_pos : 0 < σ := by linarith
  have hbu : (1 / 2 : ℝ≥0∞) ≤ bimodalUniform η (Set.Ioc (1 - η) (1 + η)) := by
    have hR : TauCeti.Probability.uniformMeasure (1 - η) (1 + η) (Set.Ioc (1 - η) (1 + η)) = 1 :=
      by rw [TauCeti.Probability.uniformMeasure_apply, Set.inter_self, Real.volume_Ioc,
        show 1 + η - (1 - η) = 2 * η by ring,
        ENNReal.inv_mul_cancel (by positivity) ENNReal.ofReal_ne_top]
    rw [bimodalUniform_def, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, hR,
      mul_one]; exact le_add_self
  have hnot_std : ¬ ((bimodalUniform η).map
      (fun x : ℝ ↦ (x - distMean (bimodalUniform η)) / distStdDev (bimodalUniform η)) ≤
      ENNReal.ofReal M • volume) := fun hle ↦ by
    let S : Set ℝ := Set.Ioc ((1 - η) / σ) ((1 + η) / σ)
    have hpre :
        (fun x : ℝ ↦ (x - distMean (bimodalUniform η)) / distStdDev (bimodalUniform η)) ⁻¹' S =
          Set.Ioc (1 - η) (1 + η) := by
      ext x; simp only [S, Set.mem_preimage, Set.mem_Ioc, hmean, sub_zero]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨(div_lt_div_iff_of_pos_right hσ_pos).mp h1,
        (div_le_div_iff_of_pos_right hσ_pos).mp h2⟩,
        fun ⟨h1, h2⟩ ↦ ⟨(div_lt_div_iff_of_pos_right hσ_pos).mpr h1,
          (div_le_div_iff_of_pos_right hσ_pos).mpr h2⟩⟩
    have hnu : (1 / 2 : ℝ≥0∞) ≤ (bimodalUniform η).map
        (fun x : ℝ ↦ (x - distMean (bimodalUniform η)) / distStdDev (bimodalUniform η)) S := by
      rwa [Measure.map_apply (by fun_prop) measurableSet_Ioc, hpre]
    have hbd := (hnu.trans (hle S)).trans_eq (by rw [smul_apply, smul_eq_mul, Real.volume_Ioc,
      show (1 + η) / σ - (1 - η) / σ = 2 * η / σ by ring, ← ENNReal.ofReal_mul hM.le])
    have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hbd
    rw [ENNReal.toReal_ofReal (by positivity), show ENNReal.toReal (1 / 2 : ℝ≥0∞) = 1 / 2 by
      simp [ENNReal.toReal_inv]] at hreal
    have : 2 * η / σ ≤ 2 * η := div_le_self (by positivity) hσ1
    nlinarith
  have hnot_unstd : ¬ (bimodalUniform η ≤ ENNReal.ofReal M • volume) := fun hle ↦ by
    have hbd := (hbu.trans (hle (Set.Ioc (1 - η) (1 + η)))).trans_eq (by
      rw [smul_apply, smul_eq_mul, Real.volume_Ioc, show 1 + η - (1 - η) = 2 * η by ring,
        ← ENNReal.ofReal_mul hM.le])
    have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hbd
    rw [ENNReal.toReal_ofReal (by positivity), show ENNReal.toReal (1 / 2 : ℝ≥0∞) = 1 / 2 by
      simp [ENNReal.toReal_inv]] at hreal
    linarith
  exact ⟨η, ⟨hη0, hη1⟩, hnot_std, hnot_unstd, fun c hc ↦ hnot_std hc.standardized_le_smul_volume⟩

private lemma centeredMeanCdf_bimodalUniform_eq_half {r : ℕ} :
    let m := 2 * r + 1; let p := bimodalUniform (1 / (4 * (m : ℝ)))
    centeredMeanCdf p m (7 / (10 * (m : ℝ))) = 1 / 2 := by
  intro m p; let η : ℝ := 1 / (4 * (m : ℝ))
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hη0 : 0 < η := by dsimp [η]; positivity
  have hη4 : η ≤ 1 / 4 := by
    dsimp [η]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith [show (1 : ℝ) ≤ (m : ℝ) by exact_mod_cast (by omega : 1 ≤ m)]
  have _ := bimodalUniform_isProb hη0
  obtain ⟨hmean, _, _, _⟩ := bimodalUniform_moments hη0
  obtain ⟨_, _, _, _, _, _, _, hsym, _⟩ :=
    bimodalUniform_mem_unguarded_class hη0 (hη4.trans (by norm_num))
  have hlaw_neg := centeredMeanLaw_map_neg_eq hsym (by omega : 1 ≤ m)
  let G : Set ℝ := Set.Ioc (-1 - η) (-1 + η) ∪ Set.Ioc (1 - η) (1 + η)
  have hG_null : p Gᶜ = 0 := by
    have h1 : Gᶜ ∩ Set.Ioc (-1 - η) (-1 + η) = ∅ := by
      ext x; simp only [G, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_union,
        Set.mem_empty_iff_false, iff_false, not_and]; intro hx hL; exact hx (Or.inl hL)
    have h2 : Gᶜ ∩ Set.Ioc (1 - η) (1 + η) = ∅ := by
      ext x; simp only [G, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_union,
        Set.mem_empty_iff_false, iff_false, not_and]; intro hx hR; exact hx (Or.inr hR)
    change (bimodalUniform η) Gᶜ = 0
    rw [bimodalUniform_def, add_apply, smul_apply, smul_apply,
      TauCeti.Probability.uniformMeasure_apply, TauCeti.Probability.uniformMeasure_apply,
      h1, h2]; simp
  have hpi_null : (Measure.pi fun _ : Fin m ↦ p) {y : Fin m → ℝ | ∃ j : Fin m, y j ∉ G} = 0 := by
    rw [show {y : Fin m → ℝ | ∃ j : Fin m, y j ∉ G} =
      ⋃ j : Fin m, (fun y : Fin m → ℝ ↦ y j) ⁻¹' Gᶜ by ext y; simp]
    refine le_antisymm ((measure_iUnion_le _).trans_eq ?_) bot_le
    have hterm (j : Fin m) : (Measure.pi fun _ : Fin m ↦ p)
        (((fun y : Fin m → ℝ ↦ y j) ⁻¹' G)ᶜ) = 0 := by
      rw [← Set.preimage_compl, (measurePreserving_eval (fun _ : Fin m ↦ p) j).measure_preimage
        (measurableSet_Ioc.union measurableSet_Ioc).compl.nullMeasurableSet, hG_null]
    simp [hterm]
  let t : ℝ := 7 / (10 * (m : ℝ)); have ht_pos : 0 < t := by dsimp [t]; positivity
  have hIcc_null : centeredMeanLaw p m (Set.Icc (-t) t) = 0 := by
    rw [centeredMeanLaw_def, hmean, Measure.map_apply (measurable_centeredBlockAvg m 0)
      measurableSet_Icc]
    refine measure_mono_null (fun y hy ↦ ?_) hpi_null
    by_contra hgood; simp only [Set.mem_ofPred_eq, not_exists, not_not] at hgood
    let b : Fin m → ℤ := fun j ↦ if y j < 0 then -1 else 1
    let S_b : ℤ := ∑ j : Fin m, b j
    have hSb_odd : Odd S_b := by
      let c : ℕ := (Finset.univ.filter fun j : Fin m ↦ y j < 0).card
      rw [show S_b = ∑ j : Fin m, ((1 : ℤ) - if y j < 0 then 2 else 0) from
          Finset.sum_congr rfl fun j _ ↦ by dsimp [b]; split_ifs <;> norm_num,
        Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_one, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      exact ⟨(r : ℤ) - (c : ℤ), by dsimp [m, c]; omega⟩
    have hSb_abs : (1 : ℝ) ≤ |(S_b : ℝ)| := by
      exact_mod_cast Int.one_le_abs fun h0 ↦ by
        rw [h0] at hSb_odd; obtain ⟨u, hu⟩ := hSb_odd; omega
    have hdiff_j (j : Fin m) : |y j - (b j : ℝ)| ≤ η := by
      rcases hgood j with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hneg : y j < 0 := by linarith
        dsimp [b]; rw [ite_eq_left_iff.mpr (fun h ↦ absurd hneg h)]; push_cast
        rw [abs_le]; constructor <;> linarith
      · have hpos : ¬ y j < 0 := by linarith
        dsimp [b]; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hpos)]; push_cast
        rw [abs_le]; constructor <;> linarith
    have hdiff_sum : |∑ j : Fin m, y j - (S_b : ℝ)| ≤ 1 / 4 := by
      rw [show ∑ j : Fin m, y j - (S_b : ℝ) = ∑ j : Fin m, (y j - (b j : ℝ)) by
        dsimp [S_b]; push_cast; rw [Finset.sum_sub_distrib]]
      calc |∑ j : Fin m, (y j - (b j : ℝ))|
          ≤ ∑ j : Fin m, |y j - (b j : ℝ)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j : Fin m, η := Finset.sum_le_sum fun j _ ↦ hdiff_j j
        _ = (m : ℝ) * η := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ = 1 / 4 := by dsimp [η]; rw [mul_one_div, div_eq_iff (by positivity)]; ring
    have hy_sum : 3 / 4 ≤ |∑ j : Fin m, y j| := by
      have htri : |(S_b : ℝ)| ≤ |∑ j : Fin m, y j| + |(S_b : ℝ) - ∑ j : Fin m, y j| := by
        simpa using abs_add_le (∑ j : Fin m, y j) ((S_b : ℝ) - ∑ j : Fin m, y j)
      rw [abs_sub_comm] at htri; linarith
    simp only [Set.mem_preimage, Set.mem_Icc, centeredBlockAvg_def, sub_zero] at hy
    have havg_abs : |((m : ℝ)⁻¹ * ∑ j : Fin m, y j)| ≤ t := abs_le.mpr hy
    rw [abs_mul, abs_of_pos (inv_pos.mpr hm_pos)] at havg_abs
    have h1 := (inv_mul_le_iff₀ hm_pos).mp
      ((mul_le_mul_of_nonneg_left hy_sum (by positivity)).trans havg_abs)
    have h2 : (3 / 4 : ℝ) ≤ 7 / 10 := h1.trans_eq (by dsimp [t]; field_simp [hm_pos.ne'])
    norm_num at h2
  have hsing : centeredMeanLaw p m {t} = 0 :=
    measure_mono_null (Set.singleton_subset_iff.mpr (Set.mem_Icc.mpr ⟨by linarith, le_rfl⟩))
      hIcc_null
  have hIoc_null : centeredMeanLaw p m (Set.Ioc (-t) t) = 0 :=
    measure_mono_null Set.Ioc_subset_Icc_self hIcc_null
  have hsym_ci : (centeredMeanLaw p m).real (Set.Iic (-t)) =
      (centeredMeanLaw p m).real (Set.Ici t) := by
    conv_lhs => rw [← hlaw_neg]
    rw [map_measureReal_apply measurable_neg measurableSet_Iic,
      show Neg.neg ⁻¹' Set.Iic (-t) = Set.Ici t by ext x; simp]
  have hic_eq : (centeredMeanLaw p m).real (Set.Iic t) =
      (centeredMeanLaw p m).real (Set.Iic (-t)) := by
    rw [show Set.Iic t = Set.Iic (-t) ∪ Set.Ioc (-t) t from
        (Set.Iic_union_Ioc_eq_Iic (by linarith)).symm,
      measureReal_union (Set.disjoint_left.mpr fun x h1 h2 ↦ by
        linarith [Set.mem_Iic.mp h1, (Set.mem_Ioc.mp h2).1]) measurableSet_Ioc,
      show (centeredMeanLaw p m).real (Set.Ioc (-t) t) = 0 by simp [measureReal_def, hIoc_null],
      add_zero]
  have huniv_eq : (centeredMeanLaw p m).real (Set.Iic t) +
      (centeredMeanLaw p m).real (Set.Ici t) = 1 := by
    have hu := measureReal_union_add_inter (μ := centeredMeanLaw p m) (s := Set.Iic t)
      (t := Set.Ici t) measurableSet_Ici
    rw [Set.Iic_union_Ici, Set.Iic_inter_Ici, Set.Icc_self, probReal_univ, measureReal_def, hsing,
      ENNReal.toReal_zero, add_zero] at hu; exact hu.symm
  rw [centeredMeanCdf_def, cdf_eq_real]; linarith

/-- For every odd block size `m = 2 r + 1`, `bimodalUniform (1 / (4 * m))` has
normal-approximation discrepancy `normalApproxGap p m ≥ 1 / (8 * √m)`, disproving Johnston's
`O(m^{-1})` (`s = 3`) rate when no density bound `M` is imposed. -/
theorem normalApproxGap_bimodalUniform_ge (r : ℕ) :
    let m := 2 * r + 1; let p := bimodalUniform (1 / (4 * (m : ℝ)))
    1 / (8 * Real.sqrt (m : ℝ)) ≤ normalApproxGap p m := by
  intro m p; let η : ℝ := 1 / (4 * (m : ℝ))
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hη0 : 0 < η := by dsimp [η]; positivity
  have hη4 : η ≤ 1 / 4 := by
    dsimp [η]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith [show (1 : ℝ) ≤ (m : ℝ) by exact_mod_cast (by omega : 1 ≤ m)]
  obtain ⟨_, _, _, _, hσ1, _, hσ11, _, _⟩ :=
    bimodalUniform_mem_unguarded_class hη0 (hη4.trans (by norm_num))
  have hσ_le : distStdDev p ≤ 11 / 10 := hσ11 hη4
  have hσ_pos : 0 < distStdDev p := by linarith
  let t₀ : ℝ := (7 / (10 * (m : ℝ))) * Real.sqrt (m : ℝ) / distStdDev p
  have ht₀_pos : 0 < t₀ := by dsimp [t₀]; positivity
  have ht₀_ge : 7 / (11 * Real.sqrt (m : ℝ)) ≤ t₀ := by
    dsimp [t₀]; have hsqrt_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
    have hrew : (7 / (10 * (m : ℝ))) * Real.sqrt (m : ℝ) = 7 / (10 * Real.sqrt (m : ℝ)) := by
      have hsq : Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ) = (m : ℝ) := Real.mul_self_sqrt hm_pos.le
      field_simp [hm_pos.ne', hsqrt_pos.ne']; linarith
    rw [hrew, div_div]; refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
    nlinarith [hσ_le, hsqrt_pos]
  have ht₀_le : t₀ ≤ 7 / 10 := by
    dsimp [t₀]
    have h1 : Real.sqrt (m : ℝ) / (m : ℝ) ≤ 1 := by
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
      rw [div_le_one hm_pos]; nlinarith [Real.sq_sqrt hm_pos.le, Real.sqrt_nonneg (m : ℝ), hm1]
    rw [show (7 / (10 * (m : ℝ))) * Real.sqrt (m : ℝ) = (7 / 10) * (Real.sqrt (m : ℝ) / (m : ℝ))
      by ring]
    exact (div_le_self (by positivity) hσ1).trans (by nlinarith)
  have hexp_14 : Real.exp (1 / 4) < 4 / 3 := by
    have hpow : (Real.exp (1 / 4)) ^ 4 < (4 / 3 : ℝ) ^ 4 := by
      rw [show (Real.exp (1 / 4)) ^ 4 = Real.exp 1 by rw [← Real.exp_nat_mul]; norm_num]
      linarith [Real.exp_one_lt_three]
    by_contra hge; push Not at hge
    linarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 4 / 3) hge 4]
  have hinv_2pi : 20 / 51 ≤ (Real.sqrt (2 * Real.pi))⁻¹ := by
    have hsqrt_2pi : Real.sqrt (2 * Real.pi) < 51 / 20 :=
      (Real.sqrt_lt' (by norm_num)).mpr (by linarith [Real.pi_lt_d2])
    rw [show (20 / 51 : ℝ) = (51 / 20)⁻¹ by norm_num]
    exact inv_anti₀ (Real.sqrt_pos.mpr Real.two_pi_pos) hsqrt_2pi.le
  have hderiv (x : ℝ) := TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero x
  obtain ⟨ξ, hξ, hsl⟩ := exists_hasDerivAt_eq_slope (cdf (gaussianReal 0 1))
    (gaussianPDFReal 0 1) ht₀_pos (fun x _ ↦ (hderiv x).continuousAt.continuousWithinAt)
    (fun x _ ↦ hderiv x)
  have hpdf_lb : (5 / 17 : ℝ) ≤ gaussianPDFReal 0 1 ξ := by
    have hd := congrFun (gaussianPDFReal_def 0 1) ξ
    simp only [NNReal.coe_one, mul_one, sub_zero] at hd
    rw [hd, show -(ξ ^ 2) / 2 = -(ξ ^ 2 / 2) by ring, Real.exp_neg]
    have hle : Real.exp (ξ ^ 2 / 2) ≤ 4 / 3 :=
      (Real.exp_le_exp.mpr (by nlinarith [hξ.1, hξ.2])).trans hexp_14.le
    have hinv_e : (3 / 4 : ℝ) ≤ (Real.exp (ξ ^ 2 / 2))⁻¹ := by
      rw [show (3 / 4 : ℝ) = (4 / 3)⁻¹ by norm_num]; exact inv_anti₀ (Real.exp_pos _) hle
    calc (5 / 17 : ℝ) = (20 / 51) * (3 / 4) := by norm_num
      _ ≤ (Real.sqrt (2 * Real.pi))⁻¹ * (Real.exp (ξ ^ 2 / 2))⁻¹ :=
          mul_le_mul hinv_2pi hinv_e (by norm_num) (by positivity)
  have hcdf_diff : (5 / 17 : ℝ) * t₀ ≤ stdNormalCdf t₀ - 1 / 2 := by
    rw [TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero, sub_zero,
      eq_div_iff ht₀_pos.ne'] at hsl
    rw [stdNormalCdf_def]; nlinarith [mul_le_mul_of_nonneg_left hpdf_lb ht₀_pos.le]
  have hgap_ge := abs_centeredMeanCdf_sub_stdNormalCdf_le_normalApproxGap p m t₀
  have harg : distStdDev p * t₀ / Real.sqrt (m : ℝ) = 7 / (10 * (m : ℝ)) := by
    dsimp [t₀]; field_simp [hσ_pos.ne', (Real.sqrt_pos.mpr hm_pos).ne']
  rw [harg, centeredMeanCdf_bimodalUniform_eq_half] at hgap_ge
  have h1 : 35 / (187 * Real.sqrt (m : ℝ)) ≤ stdNormalCdf t₀ - 1 / 2 :=
    calc 35 / (187 * Real.sqrt (m : ℝ)) = (5 / 17 : ℝ) * (7 / (11 * Real.sqrt (m : ℝ))) := by ring
      _ ≤ (5 / 17 : ℝ) * t₀ := mul_le_mul_of_nonneg_left ht₀_ge (by norm_num)
      _ ≤ stdNormalCdf t₀ - 1 / 2 := hcdf_diff
  have h2 : 1 / (8 * Real.sqrt (m : ℝ)) ≤ 35 / (187 * Real.sqrt (m : ℝ)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [Real.sqrt_pos.mpr hm_pos]
  exact h2.trans (h1.trans (((le_abs_self _).trans_eq (abs_sub_comm _ _)).trans hgap_ge))

/-- Without a standardized density bound `M`, Johnston's `O(m^{-1})` normal-approximation rate for
`s = 3` fails over `MemSubGaussianClass 2` + `p ≪ volume` + 3-moment matching. -/
theorem counterexample_johnston_rate_without_density_bound {C : ℝ} (hC : 0 < C) :
    ∃ (m : ℕ) (p : Measure ℝ), 1 ≤ m ∧ Odd m ∧ p ≪ volume ∧ MemSubGaussianClass 2 p ∧
      1 ≤ distStdDev p ∧ distStdDev p ≤ 2 ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
        (∫ x : ℝ, ((x - distMean p) / distStdDev p) ^ j ∂p) =
          ∫ z : ℝ, z ^ j ∂gaussianReal 0 1) ∧
      C / (m : ℝ) < normalApproxGap p m := by
  obtain ⟨r, hr⟩ : ∃ r : ℕ, (8 * C) ^ 2 + 1 ≤ (r : ℝ) := ⟨⌈(8 * C) ^ 2 + 1⌉₊, Nat.le_ceil _⟩
  let m : ℕ := 2 * r + 1; let η : ℝ := 1 / (4 * (m : ℝ))
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hm_gt : (8 * C) ^ 2 < (m : ℝ) := by
    have : (r : ℝ) ≤ (m : ℝ) := by dsimp [m]; push_cast; linarith
    linarith
  have hsqrt_gt : 8 * C < Real.sqrt (m : ℝ) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 8 * C)]; exact Real.sqrt_lt_sqrt (by positivity) hm_gt
  have hη0 : 0 < η := by dsimp [η]; positivity
  have hη1 : η ≤ 1 := by
    dsimp [η]; rw [div_le_one (by positivity)]
    linarith [show (1 : ℝ) ≤ m by exact_mod_cast (by omega : 1 ≤ m)]
  obtain ⟨_, hac, hsg, _, hσ1, hσ2, _, _, hmatch⟩ := bimodalUniform_mem_unguarded_class hη0 hη1
  have hlt : C / (m : ℝ) < 1 / (8 * Real.sqrt (m : ℝ)) := by
    rw [div_lt_div_iff₀ hm_pos (by positivity)]
    have hsq : Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ) = (m : ℝ) := Real.mul_self_sqrt hm_pos.le
    nlinarith [Real.sqrt_pos.mpr hm_pos]
  exact ⟨m, bimodalUniform η, by omega, ⟨r, rfl⟩, hac, hsg, hσ1, hσ2, hmatch,
    hlt.trans_le (normalApproxGap_bimodalUniform_ge r)⟩

/-- Erratum E6 (`paper.tex:447-455`, Theorem 4.3 at `s = 3`): without the standardized density
bound `M`, NO constants `C > 0, α_max > 0` can satisfy Theorem 4.3's `α^{3/4}` rate over the
unguarded class (`MemSubGaussianClass 2`, `p ≪ volume`, `1 ≤ distStdDev ≤ 2`, 3-moment match). -/
theorem counterexample_thm43_without_density_bound {ξ C α_max : ℝ}
    (hξ : 0 < ξ) (hC : 0 < C) (hα_max : 0 < α_max) :
    ∃ (n k : ℕ) (_ : NeZero k) (α δ : ℝ) (blocks : Fin k → Finset (Fin n)) (p : Measure ℝ)
      (P : Measure (UniformAttackSpace n ⌊α * (n : ℝ)⌋₊))
      (Xstar X : Fin n → UniformAttackSpace n ⌊α * (n : ℝ)⌋₊ → ℝ),
      1 ≤ n ∧ k ≤ n ∧ 0 < α ∧ α < α_max ∧
      2 * Real.exp (-ξ * (n : ℝ) ^ (((3 : ℝ) - 1) / ((3 : ℝ) + 1)) / 18) < δ ∧ δ ≤ 1 ∧
      k = ⌈ξ * α ^ (2 / ((3 : ℝ) + 1)) * (n : ℝ)⌉₊ ∧ IsDisjointBlockFamily blocks ∧
      p ≪ volume ∧ MemSubGaussianClass 2 p ∧ 1 ≤ distStdDev p ∧ distStdDev p ≤ 2 ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
        (∫ x : ℝ, ((x - distMean p) / distStdDev p) ^ j ∂p) =
          ∫ z : ℝ, z ^ j ∂gaussianReal 0 1) ∧
      IsProbabilityMeasure P ∧ IsAlphaContaminated p α Xstar X P ∧
      ¬ (1 - δ ≤ P.real {ω | |medianOfMeans blocks (X · ω) - distMean p| ≤
        C * distStdDev p * (Real.sqrt (Real.log (2 / δ) / (n : ℝ)) +
          α ^ ((3 : ℝ) / ((3 : ℝ) + 1)))}) := by
  obtain ⟨p₀, hp₀_pos, hlb⟩ := mom_lower_bound_of_cdf_le (C₁ := 12) (by norm_num)
  let δ : ℝ := min (p₀ / 2) (1 / 2)
  have hδ0 : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδ1 : δ ≤ 1 := (min_le_right _ _).trans (by norm_num)
  have hδ_lt_p₀ : δ < p₀ := (min_le_left _ _).trans_lt (by linarith only [hp₀_pos])
  let B_sub := max (1 / (ξ * Real.sqrt α_max)) ((10 * C / (ξ ^ (3 / 2 : ℝ))) ^ 2)
  let B_m : ℝ := max (2 / ξ ^ 2) B_sub + 1
  obtain ⟨r, hr⟩ : ∃ r : ℕ, B_m ≤ (r : ℝ) := ⟨⌈B_m⌉₊, Nat.le_ceil _⟩
  let m : ℕ := 2 * r + 1; have hm_ge1 : 1 ≤ m := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_ge1
  have hm_ge_Bm : B_m ≤ (m : ℝ) := hr.trans (by dsimp [m]; push_cast; linarith)
  have hξ2m : 2 < ξ ^ 2 * (m : ℝ) := by
    have h1 : 2 / ξ ^ 2 < (m : ℝ) := by
      dsimp [B_m] at hm_ge_Bm; linarith [le_max_left (2 / ξ ^ 2) B_sub]
    exact ((div_lt_iff₀ (sq_pos_of_pos hξ)).mp h1).trans_eq (mul_comm _ _)
  let α : ℝ := (ξ * (m : ℝ)) ^ (-2 : ℝ)
  have hα_pos : 0 < α := by dsimp [α]; positivity
  have hα_eq_div : α = 1 / (ξ * (m : ℝ)) ^ 2 := by
    dsimp [α]; rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by positivity),
      Real.rpow_natCast, one_div]
  have hα_lt_max : α < α_max := by
    have h1 : 1 / (ξ * Real.sqrt α_max) < (m : ℝ) := by
      dsimp [B_m] at hm_ge_Bm
      linarith [(le_max_left (1 / (ξ * Real.sqrt α_max)) _).trans
        (le_max_right (2 / ξ ^ 2) B_sub)]
    rw [div_lt_iff₀ (by positivity)] at h1
    have hsq := pow_lt_pow_left₀ h1 (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : 2 ≠ 0)
    rw [one_pow, show ((m : ℝ) * (ξ * Real.sqrt α_max)) ^ 2 = (ξ * (m : ℝ)) ^ 2 * α_max by
      rw [mul_pow, mul_pow, Real.sq_sqrt hα_max.le]; ring] at hsq
    rw [hα_eq_div, div_lt_iff₀ (by positivity)]; linarith only [hsq]
  have hsqrt_m_gt : 10 * C / (ξ ^ (3 / 2 : ℝ)) < Real.sqrt (m : ℝ) := by
    have h1 : (10 * C / (ξ ^ (3 / 2 : ℝ))) ^ 2 < (m : ℝ) := by
      dsimp [B_m] at hm_ge_Bm
      linarith [(le_max_right (1 / (ξ * Real.sqrt α_max)) _).trans
        (le_max_right (2 / ξ ^ 2) B_sub)]
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 10 * C / (ξ ^ (3 / 2 : ℝ)))]
    exact Real.sqrt_lt_sqrt (by positivity) h1
  let η : ℝ := 1 / (4 * (m : ℝ)); let p : Measure ℝ := bimodalUniform η
  have hη0 : 0 < η := by dsimp [η]; positivity
  have hη1 : η ≤ 1 := by
    dsimp [η]; rw [div_le_one (by positivity)]
    linarith [show (1 : ℝ) ≤ (m : ℝ) by exact_mod_cast hm_ge1]
  obtain ⟨_, hac, hsg, _, hσ1, hσ2, _, _, hmatch⟩ := bimodalUniform_mem_unguarded_class hη0 hη1
  have hlog2δ_pos : 0 < Real.log (2 / δ) := Real.log_pos ((one_lt_div hδ0).mpr (by linarith))
  let B_K : ℝ := ξ ^ 2 * (m : ℝ) + ((18 / ξ) * Real.log (2 / δ)) ^ 2 +
    (10 * C * (m : ℝ)) ^ 2 * Real.log (2 / δ) + 2
  obtain ⟨K, hK⟩ : ∃ K : ℕ, B_K ≤ (K : ℝ) := ⟨⌈B_K⌉₊, Nat.le_ceil _⟩
  have hK_ge1 : 1 ≤ K := by
    have : 0 ≤ ξ ^ 2 * (m : ℝ) + ((18 / ξ) * Real.log (2 / δ)) ^ 2 +
      (10 * C * (m : ℝ)) ^ 2 * Real.log (2 / δ) := by positivity
    exact_mod_cast (by linarith only [hK, this] : (1 : ℝ) ≤ (K : ℝ))
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK_ge1
  let n : ℕ := m * K; let k : ℕ := K; have : NeZero k := ⟨Nat.ne_of_gt hK_ge1⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by dsimp [n]; positivity
  have hkn : k ≤ n := by dsimp [n, k]; exact Nat.le_mul_of_pos_left K hm_ge1
  have hn_div_k : n / k = m := Nat.mul_div_cancel m hK_ge1
  have hk_eq : k = ⌈ξ * α ^ (2 / ((3 : ℝ) + 1)) * (n : ℝ)⌉₊ := by
    have hα_half : α ^ (2 / ((3 : ℝ) + 1)) = 1 / (ξ * (m : ℝ)) := by
      rw [show 2 / ((3 : ℝ) + 1) = 1 / 2 by norm_num]; dsimp [α]
      rw [← Real.rpow_mul (by positivity), show (-2 : ℝ) * (1 / 2) = -1 by norm_num,
        Real.rpow_neg_one, one_div]
    rw [hα_half, show (n : ℝ) = (m : ℝ) * (K : ℝ) by dsimp [n]; push_cast; ring,
      show ξ * (1 / (ξ * (m : ℝ))) * ((m : ℝ) * (K : ℝ)) = (K : ℝ) by
        field_simp [hξ.ne', hm_pos.ne'], Nat.ceil_natCast]
  have h1n_le_α : 1 / (n : ℝ) ≤ α := by
    rw [hα_eq_div, div_le_div_iff₀ hn_pos (by positivity), one_mul,
      show (n : ℝ) = (m : ℝ) * (K : ℝ) by dsimp [n]; push_cast; ring]
    have h1 : 0 ≤ ((18 / ξ) * Real.log (2 / δ)) ^ 2 +
      (10 * C * (m : ℝ)) ^ 2 * Real.log (2 / δ) := by positivity
    have hK_ge_ξ2m : ξ ^ 2 * (m : ℝ) ≤ (K : ℝ) := by dsimp [B_K] at hK; linarith only [hK, h1]
    nlinarith only [mul_le_mul_of_nonneg_left hK_ge_ξ2m hm_pos.le]
  have h2αn : 2 * α * (n : ℝ) < (k : ℝ) := by
    rw [hα_eq_div, show (n : ℝ) = (m : ℝ) * (K : ℝ) by dsimp [n]; push_cast; ring,
      show 2 * (1 / (ξ * (m : ℝ)) ^ 2) * ((m : ℝ) * (K : ℝ)) =
        (2 / (ξ ^ 2 * (m : ℝ))) * (K : ℝ) by field_simp [hξ.ne', hm_pos.ne']]
    exact mul_lt_of_lt_one_left hK_pos ((div_lt_one (by positivity)).mpr hξ2m)
  have hδ_cond : 2 * Real.exp (-ξ * (n : ℝ) ^ (((3 : ℝ) - 1) / ((3 : ℝ) + 1)) / 18) < δ := by
    rw [show ((3 : ℝ) - 1) / ((3 : ℝ) + 1) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
    have hnn : 0 ≤ ξ ^ 2 * (m : ℝ) + (10 * C * (m : ℝ)) ^ 2 * Real.log (2 / δ) := by positivity
    have hK_gt : ((18 / ξ) * Real.log (2 / δ)) ^ 2 < (K : ℝ) := by
      dsimp [B_K] at hK; linarith only [hK, hnn]
    have hsqrt_gt : (18 / ξ) * Real.log (2 / δ) < Real.sqrt (n : ℝ) := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ (18 / ξ) * Real.log (2 / δ))]
      exact Real.sqrt_lt_sqrt (by positivity) (hK_gt.trans_le (by exact_mod_cast hkn))
    have hlog_lt : Real.log (2 / δ) < ξ * Real.sqrt (n : ℝ) / 18 := by
      have := mul_lt_mul_of_pos_left hsqrt_gt (by positivity : 0 < ξ / 18)
      field_simp [hξ.ne'] at this ⊢; linarith only [this]
    have hexp : 2 / δ < Real.exp (ξ * Real.sqrt (n : ℝ) / 18) := by
      rw [← Real.exp_log (div_pos zero_lt_two hδ0)]; exact Real.exp_lt_exp.mpr hlog_lt
    rw [div_lt_iff₀ hδ0] at hexp
    calc 2 * Real.exp (-ξ * Real.sqrt (n : ℝ) / 18)
        = 2 * Real.exp (-(ξ * Real.sqrt (n : ℝ) / 18)) := by ring_nf
      _ < δ * Real.exp (ξ * Real.sqrt (n : ℝ) / 18) *
            Real.exp (-(ξ * Real.sqrt (n : ℝ) / 18)) := by
          nlinarith only [hexp, Real.exp_pos (-(ξ * Real.sqrt (n : ℝ) / 18))]
      _ = δ := by rw [mul_assoc, ← Real.exp_add]; simp
  let blocks : Fin k → Finset (Fin n) := fun i ↦ Finset.univ.image fun l : Fin (n / k) ↦
    ⟨i.1 * (n / k) + l.1, by have hkm := Nat.mul_div_le n k; nlinarith [i.2, l.2]⟩
  have hblocks : IsDisjointBlockFamily blocks := isDisjointBlockFamily_chunks
  let t : ℝ := 7 / (10 * (m : ℝ))
  have hcdf_le : centeredMeanCdf p (n / k) t ≤ 1 / 2 + α * ((n / k : ℕ) : ℝ) / 12 := by
    rw [hn_div_k]; dsimp [p, η, t]; rw [centeredMeanCdf_bimodalUniform_eq_half]
    linarith only [show 0 ≤ α * (m : ℝ) / 12 by positivity]
  have _ := bimodalUniform_isProb hη0
  obtain ⟨P, Xstar, X, hP_prob, hcont, hprob_lb⟩ :=
    hlb (by dsimp [n]; omega) hkn h1n_le_α h2αn p hsg.memFiniteTwo.integrable_id
      hblocks (by dsimp [t]; positivity) hcdf_le
  let rhs : ℝ := C * distStdDev p * (Real.sqrt (Real.log (2 / δ) / (n : ℝ)) +
    α ^ ((3 : ℝ) / ((3 : ℝ) + 1)))
  have hterm1 :
      C * distStdDev p * Real.sqrt (Real.log (2 / δ) / (n : ℝ)) < 1 / (5 * (m : ℝ)) := by
    have hnn : 0 ≤ ξ ^ 2 * (m : ℝ) + ((18 / ξ) * Real.log (2 / δ)) ^ 2 := by positivity
    have hK_gt : (10 * C * (m : ℝ)) ^ 2 * Real.log (2 / δ) < (K : ℝ) := by
      dsimp [B_K] at hK; linarith only [hK, hnn]
    have hdiv_lt : Real.log (2 / δ) / (n : ℝ) < (1 / (10 * C * (m : ℝ))) ^ 2 := by
      rw [div_pow, one_pow, div_lt_div_iff₀ hn_pos (by positivity), one_mul]
      linarith only [hK_gt.trans_le (by exact_mod_cast hkn : (K : ℝ) ≤ (n : ℝ))]
    have hsqrt_lt : Real.sqrt (Real.log (2 / δ) / (n : ℝ)) < 1 / (10 * C * (m : ℝ)) := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 1 / (10 * C * (m : ℝ)))]
      exact Real.sqrt_lt_sqrt (by positivity) hdiv_lt
    have h1 := mul_lt_mul_of_pos_left hsqrt_lt (by positivity : 0 < C * distStdDev p)
    have h2 : C * distStdDev p * (1 / (10 * C * (m : ℝ))) ≤
        2 * C * (1 / (10 * C * (m : ℝ))) :=
      mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_left hσ2 hC.le).trans_eq (mul_comm _ _)) (by positivity)
    exact (h1.trans_le h2).trans_eq (by field_simp [hC.ne', hm_pos.ne']; ring)
  have hterm2 : C * distStdDev p * α ^ ((3 : ℝ) / ((3 : ℝ) + 1)) < 1 / (5 * (m : ℝ)) := by
    have hα34 : α ^ ((3 : ℝ) / ((3 : ℝ) + 1)) =
        1 / (ξ ^ (3 / 2 : ℝ) * ((m : ℝ) * Real.sqrt (m : ℝ))) := by
      rw [show (3 : ℝ) / ((3 : ℝ) + 1) = 3 / 4 by norm_num]; dsimp [α]
      rw [← Real.rpow_mul (by positivity), show (-2 : ℝ) * (3 / 4) = -(3 / 2 : ℝ) by norm_num,
        Real.rpow_neg (by positivity), Real.mul_rpow hξ.le hm_pos.le,
        show (m : ℝ) ^ (3 / 2 : ℝ) = (m : ℝ) * Real.sqrt (m : ℝ) by
          rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hm_pos, Real.rpow_one,
            ← Real.sqrt_eq_rpow], one_div]
    rw [hα34]
    have h1 : 10 * C < ξ ^ (3 / 2 : ℝ) * Real.sqrt (m : ℝ) := by
      have := (div_lt_iff₀ (Real.rpow_pos_of_pos hξ _)).mp hsqrt_m_gt
      linarith only [this, mul_comm (Real.sqrt (m : ℝ)) (ξ ^ (3 / 2 : ℝ))]
    have h2 : 10 * C * (m : ℝ) < ξ ^ (3 / 2 : ℝ) * ((m : ℝ) * Real.sqrt (m : ℝ)) :=
      (mul_lt_mul_of_pos_right h1 hm_pos).trans_eq (by ring)
    have h3 : 2 * C * (1 / (ξ ^ (3 / 2 : ℝ) * ((m : ℝ) * Real.sqrt (m : ℝ)))) <
        1 / (5 * (m : ℝ)) := by
      rw [mul_one_div, div_lt_div_iff₀ (by positivity) (by positivity), one_mul]
      linarith only [h2, show 2 * C * (5 * (m : ℝ)) = 10 * C * (m : ℝ) by ring]
    exact (mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left hσ2 hC.le).trans_eq (mul_comm _ _)) (by positivity)).trans_lt h3
  have hrhs_lt_t : rhs < t := by
    have hsum : rhs < 2 / (5 * (m : ℝ)) := by
      dsimp [rhs]; rw [mul_add]; exact (add_lt_add hterm1 hterm2).trans_eq (by ring)
    have h25 : 2 / (5 * (m : ℝ)) < t := by
      dsimp [t]; rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      linarith only [mul_lt_mul_of_pos_right (by norm_num : (20 : ℝ) < 35) hm_pos]
    exact hsum.trans h25
  have hsub : {ω | |medianOfMeans blocks (X · ω) - distMean p| ≤ rhs} ⊆
      {ω | t ≤ |medianOfMeans blocks (X · ω) - distMean p|}ᶜ := fun ω hω ↦ by
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, not_le] at hω ⊢; exact hω.trans_lt hrhs_lt_t
  have hmeas_E : MeasurableSet {ω | t ≤ |medianOfMeans blocks (X · ω) - distMean p|} :=
    measurableSet_le measurable_const (continuous_abs.measurable.comp
      (((measurable_medianOfMeans blocks).comp
        (measurable_pi_iff.mpr hcont.measurable_contaminated)).sub measurable_const))
  have hbad_le : P.real {ω | |medianOfMeans blocks (X · ω) - distMean p| ≤ rhs} ≤ 1 - p₀ := by
    refine (measureReal_mono hsub).trans ?_
    rw [measureReal_compl hmeas_E, probReal_univ]; linarith only [hprob_lb]
  refine ⟨n, k, inferInstance, α, δ, blocks, p, P, Xstar, X, by dsimp [n]; omega, hkn,
    hα_pos, hα_lt_max, hδ_cond, hδ1, hk_eq, hblocks, hac, hsg, hσ1, hσ2, hmatch, hP_prob,
    hcont, ?_⟩
  change ¬ (1 - δ ≤ P.real {ω | |medianOfMeans blocks (X · ω) - distMean p| ≤ rhs})
  exact not_le.mpr (lt_of_le_of_lt hbad_le (sub_lt_sub_left hδ_lt_p₀ 1))

end Papers.arxiv_2510_07867
