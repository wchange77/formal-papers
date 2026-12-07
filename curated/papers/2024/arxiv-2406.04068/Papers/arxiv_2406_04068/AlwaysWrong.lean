module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muthu Chidambaram, Rong Ge, "Reassessing
   How to Compare and Improve the Calibration of Machine Learning Models", arXiv:2406.04068
   (v1), https://arxiv.org/abs/2406.04068v1. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_04068.Defs

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondexpL1

/-!
# Confidence-Loss vs. Full-Loss Pitfall (`counterex`, Section 4.1)

This module formalizes Proposition `counterex` (`\eqref{msegap}`) from Section 4.1
(`sec:confcal`) and Appendix B (`sec:confcalproofs`) of Chidambaram and Ge (2024)
(`arXiv:2406.04068v1`):

1. `alwaysWrongPredictor`: the predictor assigning `1 / k + ε` to an always-wrong class
   `ytilde x ≠ ystar x` and `1 / k - ε / (k - 1)` to all remaining classes.
2. `condDistrib_eq_one_iff_ae_eq` and `condProbVec_eq_oneHotSimplex_of_ae_eq`: equivalence
   between deterministic regular conditional labels and `Y = ystar ∘ X` almost surely.
3. `counterex_exact` and `counterex`: exact evaluation and asymptotic separation showing that the
   1D confidence-calibration MSE equals `(1 / k + ε)^2 = O(1 / k)` (in fact `O(1 / k^2)` when
   `ε = O(1 / k)`), whereas the full multi-class MSE is bounded below by `1 / 4 = Ω(1)`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2406_04068

section AlwaysWrong

/-- The "always wrong" simplex predictor (Proposition `counterex`): puts probability
`1 / k + ε` on `ytilde x` and `1 / k - ε / (k - 1)` on every other coordinate. -/
@[expose] noncomputable def alwaysWrongPredictor {α : Type*} {k : ℕ} (ytilde : α → Fin k) (ε : ℝ)
    (x : α) : EuclideanSpace ℝ (Fin k) :=
  WithLp.toLp 2 (fun i : Fin k ↦
    if i = ytilde x then 1 / (k : ℝ) + ε else 1 / (k : ℝ) - ε / ((k : ℝ) - 1))

@[simp]
lemma alwaysWrongPredictor_apply {α : Type*} {k : ℕ} (ytilde : α → Fin k) (ε : ℝ)
    (x : α) (i : Fin k) :
    alwaysWrongPredictor ytilde ε x i =
      if i = ytilde x then 1 / (k : ℝ) + ε else 1 / (k : ℝ) - ε / ((k : ℝ) - 1) :=
  rfl

lemma alwaysWrongPredictor_mem_simplexSet {α : Type*} {k : ℕ} (hk : 2 ≤ k) (ytilde : α → Fin k)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ ((k : ℝ) - 1) / k) (x : α) :
    alwaysWrongPredictor ytilde ε x ∈ simplexSet k := by
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  rw [mem_simplexSet_iff, isProbDist_iff]
  refine ⟨fun i ↦ ?_, ?_⟩
  · simp only [alwaysWrongPredictor_apply]
    split_ifs
    · positivity
    · have hdiv : ε / ((k : ℝ) - 1) ≤ 1 / (k : ℝ) :=
        (div_le_iff₀ hk1_pos).mpr <| by
          simpa [one_div, mul_comm, div_eq_mul_inv] using hε1
      linarith
  · have hsum : ∑ i : Fin k,
        (if i = ytilde x then 1 / (k : ℝ) + ε else 1 / (k : ℝ) - ε / ((k : ℝ) - 1)) =
        (1 / (k : ℝ) + ε) + ((k : ℝ) - 1) * (1 / (k : ℝ) - ε / ((k : ℝ) - 1)) := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (ytilde x))]
      simp only [↓reduceIte]
      congr 1
      have hcongr : ∑ i ∈ Finset.univ.erase (ytilde x),
          (if i = ytilde x then 1 / (k : ℝ) + ε else 1 / (k : ℝ) - ε / ((k : ℝ) - 1)) =
          ∑ _i ∈ Finset.univ.erase (ytilde x), (1 / (k : ℝ) - ε / ((k : ℝ) - 1)) :=
        Finset.sum_congr rfl fun i hi ↦
          ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.mem_erase.mp hi).1
      rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ (ytilde x)),
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega), Nat.cast_one]
    simp only [alwaysWrongPredictor_apply]
    rw [hsum, mul_sub, mul_div_cancel₀ _ hk1_pos.ne']
    have hmul : ((k : ℝ) - 1) * (1 / (k : ℝ)) = 1 - 1 / (k : ℝ) := by
      field_simp [hk_pos.ne']
    linarith

@[fun_prop]
lemma measurable_alwaysWrongPredictor {α : Type*} [MeasurableSpace α] {k : ℕ}
    {ytilde : α → Fin k} (hytilde : Measurable ytilde) (ε : ℝ) :
    Measurable (alwaysWrongPredictor ytilde ε) := by
  refine (WithLp.measurable_toLp 2 (Fin k → ℝ)).comp (measurable_pi_iff.mpr fun i ↦ ?_)
  exact Measurable.ite (measurableSet_eq_fun measurable_const hytilde) measurable_const
    measurable_const

lemma standardConfidence_alwaysWrongPredictor {α : Type*} {k : ℕ} (hk : 2 ≤ k)
    (ytilde : α → Fin k) {ε : ℝ} (hε : 0 < ε) (x : α) :
    have : NeZero k := ⟨by omega⟩
    standardConfidence (alwaysWrongPredictor ytilde ε x) = 1 / (k : ℝ) + ε := by
  have : NeZero k := ⟨by omega⟩
  have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hlt : 1 / (k : ℝ) - ε / ((k : ℝ) - 1) < 1 / (k : ℝ) + ε := by
    have h1 : 0 < ε / ((k : ℝ) - 1) := div_pos hε hk1_pos
    linarith
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ ?_
    simp only [alwaysWrongPredictor_apply]
    split_ifs
    · exact le_rfl
    · exact hlt.le
  · simpa using apply_le_standardConfidence (alwaysWrongPredictor ytilde ε x) (ytilde x)

lemma standardClassifier_alwaysWrongPredictor {α : Type*} {k : ℕ} (hk : 2 ≤ k)
    (ytilde : α → Fin k) {ε : ℝ} (hε : 0 < ε) (x : α) :
    have : NeZero k := ⟨by omega⟩
    standardClassifier (alwaysWrongPredictor ytilde ε x) = ytilde x := by
  have : NeZero k := ⟨by omega⟩
  have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hconf := standardConfidence_alwaysWrongPredictor hk ytilde hε x
  have hval := standardConfidence_apply_standardClassifier (alwaysWrongPredictor ytilde ε x)
  rw [hconf, alwaysWrongPredictor_apply] at hval
  by_contra hne
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne] at hval
  have h1 : 0 < ε / ((k : ℝ) - 1) := div_pos hε hk1_pos
  linarith

lemma condDistrib_eq_one_iff_ae_eq {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {X : Ω → α} (hX : Measurable X)
    {k : ℕ} [NeZero k] {Y : Ω → Fin k} (hY : Measurable Y) {ystar : α → Fin k}
    (hystar : Measurable ystar) :
    (∀ᵐ x ∂(μ.map X), (condDistrib Y X μ x).real {ystar x} = 1) ↔
      ∀ᵐ ω ∂μ, Y ω = ystar (X ω) := by
  let S : Set (α × Fin k) := {p | p.2 = ystar p.1}
  have hS : MeasurableSet S := measurableSet_eq_fun measurable_snd (hystar.comp measurable_fst)
  let f : α × Fin k → ℝ := fun p ↦ if p.2 = ystar p.1 then 1 else 0
  have hf_meas : StronglyMeasurable f :=
    (Measurable.ite hS measurable_const measurable_const).stronglyMeasurable
  have hf_int : Integrable (fun ω ↦ f (X ω, Y ω)) μ :=
    Integrable.of_bound
      ((hf_meas.measurable.comp (hX.prodMk hY)).aestronglyMeasurable) 1
      (ae_of_all _ fun ω ↦ by dsimp [f]; split_ifs <;> norm_num)
  have hcond := condExp_prod_ae_eq_integral_condDistrib (μ := μ) hX hY.aemeasurable hf_meas hf_int
  have hint_cd : ∀ ω, ∫ y, f (X ω, y) ∂condDistrib Y X μ (X ω) =
      (condDistrib Y X μ (X ω)).real {ystar (X ω)} := fun ω ↦ by
    have hfx : (fun y : Fin k ↦ f (X ω, y)) = ({ystar (X ω)} : Set (Fin k)).indicator 1 := by
      ext y
      by_cases hy : y = ystar (X ω) <;> simp [f, hy]
    rw [hfx, integral_indicator_one (measurableSet_singleton _)]
  have hmeas_g : Measurable (fun x : α ↦ (condDistrib Y X μ x).real {ystar x}) := by
    have hsum : (fun x : α ↦ (condDistrib Y X μ x).real {ystar x}) =
        fun x ↦ ∑ i : Fin k, if ystar x = i then (condDistrib Y X μ x).real {i} else 0 := by
      ext x
      rw [Finset.sum_eq_single (ystar x)]
      · simp
      · intro i _ hi
        simp [hi.symm]
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
    rw [hsum]
    refine Finset.measurable_sum Finset.univ fun i _ ↦ Measurable.ite ?_ ?_ measurable_const
    · exact measurableSet_eq_fun hystar measurable_const
    · exact (Kernel.measurable_coe (condDistrib Y X μ) (measurableSet_singleton i)).ennreal_toReal
  have hint_eq : ∫ x, (condDistrib Y X μ x).real {ystar x} ∂(μ.map X) =
      ∫ ω, f (X ω, Y ω) ∂μ := by
    rw [integral_map hX.aemeasurable hmeas_g.aestronglyMeasurable]
    have hcongr : (fun ω ↦ (condDistrib Y X μ (X ω)).real {ystar (X ω)}) =ᵐ[μ]
        μ[fun ω ↦ f (X ω, Y ω) | MeasurableSpace.comap X inferInstance] := by
      filter_upwards [hcond] with ω hω
      rw [← hint_cd ω, hω]
    rw [integral_congr_ae hcongr, integral_condExp hX.comap_le]
  have hf_ind : (fun ω ↦ f (X ω, Y ω)) = {ω | Y ω = ystar (X ω)}.indicator 1 := by
    ext ω
    by_cases h : Y ω = ystar (X ω) <;> simp [f, h]
  have hprob_eq : ∫ x, (condDistrib Y X μ x).real {ystar x} ∂(μ.map X) =
      μ.real {ω | Y ω = ystar (X ω)} := by
    rw [hint_eq, hf_ind]
    exact integral_indicator_one (measurableSet_eq_fun hY (hystar.comp hX))
  have hμX : IsProbabilityMeasure (μ.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).mpr inferInstance
  have hcd_le_one : ∀ x, (condDistrib Y X μ x).real {ystar x} ≤ 1 := fun x ↦
    (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  have hint_cd2 : Integrable (fun x : α ↦ (condDistrib Y X μ x).real {ystar x}) (μ.map X) :=
    Integrable.of_bound hmeas_g.aestronglyMeasurable 1 (ae_of_all _ fun x ↦ by
      rw [Real.norm_of_nonneg measureReal_nonneg]
      exact hcd_le_one x)
  have hint_diff : ∫ x, (1 - (condDistrib Y X μ x).real {ystar x}) ∂(μ.map X) =
      1 - μ.real {ω | Y ω = ystar (X ω)} := by
    rw [integral_sub (integrable_const 1) hint_cd2, integral_const, probReal_univ, one_smul,
      hprob_eq]
  constructor
  · intro h
    have hreal : μ.real {ω | Y ω = ystar (X ω)} = 1 := by
      rw [← hprob_eq]
      calc ∫ x, (condDistrib Y X μ x).real {ystar x} ∂(μ.map X)
          = ∫ _x, (1 : ℝ) ∂(μ.map X) := integral_congr_ae h
        _ = 1 := by simp
    have hcomp_zero : μ.real {ω | Y ω = ystar (X ω)}ᶜ = 0 := by
      rw [measureReal_compl
          (measurableSet_eq_fun hY (show Measurable (fun ω ↦ ystar (X ω)) from hystar.comp hX)),
        probReal_univ, hreal, sub_self]
    have hm_zero : μ {ω | Y ω = ystar (X ω)}ᶜ = 0 := by
      rwa [Measure.real, ENNReal.toReal_eq_zero_iff,
        or_iff_left (measure_ne_top μ _)] at hcomp_zero
    exact ae_iff.mpr hm_zero
  · intro h
    have hcompl : μ {ω | Y ω = ystar (X ω)}ᶜ = 0 := ae_iff.mp h
    have hadd := measure_add_measure_compl
      (measurableSet_eq_fun hY (show Measurable (fun ω ↦ ystar (X ω)) from hystar.comp hX))
      (μ := μ)
    rw [hcompl, add_zero, measure_univ] at hadd
    have hreal : μ.real {ω | Y ω = ystar (X ω)} = 1 := by
      rw [Measure.real, hadd, ENNReal.toReal_one]
    rw [hreal, sub_self] at hint_diff
    have hzero_ae : (fun x ↦ 1 - (condDistrib Y X μ x).real {ystar x}) =ᵐ[μ.map X] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae
        (ae_of_all _ fun x ↦ sub_nonneg.mpr (hcd_le_one x))
        ((integrable_const 1).sub hint_cd2)).mp hint_diff
    filter_upwards [hzero_ae] with x hx
    linarith [show (1 : ℝ) - (condDistrib Y X μ x).real {ystar x} = 0 from hx]

lemma condProbVec_eq_oneHotSimplex_of_ae_eq {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    (μ : Measure Ω) [IsFiniteMeasure μ] {X : Ω → α} (hX : Measurable X)
    {k : ℕ} [NeZero k] {Y : Ω → Fin k} (hY : AEMeasurable Y μ)
    {ystar : α → Fin k} (hystar : Measurable ystar) (hdet : ∀ᵐ ω ∂μ, Y ω = ystar (X ω)) :
    (fun ω ↦ condProbVec μ X Y (X ω)) =ᵐ[μ] fun ω ↦ oneHotSimplex (ystar (X ω)) := by
  have hcd := condProbVec_comp_ae_eq_condExp μ hX hY
  have hae_vec : (fun ω ↦ oneHotSimplex (Y ω)) =ᵐ[μ] fun ω ↦ oneHotSimplex (ystar (X ω)) := by
    filter_upwards [hdet] with ω hω
    rw [hω]
  have hce_congr :
      μ[fun ω ↦ oneHotSimplex (Y ω) | MeasurableSpace.comap X inferInstance] =ᵐ[μ]
        μ[fun ω ↦ oneHotSimplex (ystar (X ω)) | MeasurableSpace.comap X inferInstance] :=
    condExp_congr_ae hae_vec
  have hsm : StronglyMeasurable[MeasurableSpace.comap X inferInstance]
      (fun ω ↦ oneHotSimplex (ystar (X ω))) :=
    ((measurable_oneHotSimplex.comp hystar).comp
      (measurable_iff_comap_le.mpr le_rfl)).stronglyMeasurable
  have hint : Integrable (fun ω ↦ oneHotSimplex (ystar (X ω))) μ :=
    integrable_oneHotSimplex μ (hystar.comp hX).aemeasurable
  have hself := condExp_of_stronglyMeasurable hX.comap_le hsm hint
  exact hcd.trans (hce_congr.trans hself.eventuallyEq)

/-- Exact evaluations for **Proposition `counterex`** (`\eqref{msegap}`): for an always-wrong
perturbation `alwaysWrongPredictor ytilde ε` with `0 < ε ≤ (k - 1)/k`, the 1D confidence-calibration
MSE equals `(1 / k + ε)^2`, while the full multi-class squared error equals the exact sum below and
is bounded below by `1 / 4`. -/
theorem counterex_exact {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {X : Ω → α} (hX : Measurable X)
    {k : ℕ} (hk : 2 ≤ k) {Y : Ω → Fin k} (hY : Measurable Y)
    {ystar ytilde : α → Fin k} (hystar : Measurable ystar)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ ((k : ℝ) - 1) / k)
    (hdet : ∀ᵐ ω ∂μ, Y ω = ystar (X ω))
    (hwrong : ∀ᵐ ω ∂μ, ytilde (X ω) ≠ ystar (X ω)) :
    have : NeZero k := ⟨by omega⟩
    (∀ x, alwaysWrongPredictor ytilde ε x ∈ simplexSet k) ∧
      (∫ ω, (accuracyIndicator X Y (alwaysWrongPredictor ytilde ε) standardClassifier ω -
          standardConfidence (alwaysWrongPredictor ytilde ε (X ω))) ^ 2 ∂μ =
        (1 / (k : ℝ) + ε) ^ 2) ∧
      (∫ ω, ‖condProbVec μ X Y (X ω) - alwaysWrongPredictor ytilde ε (X ω)‖ ^ 2 ∂μ =
        (1 - (1 / (k : ℝ) - ε / ((k : ℝ) - 1))) ^ 2 + (1 / (k : ℝ) + ε) ^ 2 +
          ((k : ℝ) - 2) * (1 / (k : ℝ) - ε / ((k : ℝ) - 1)) ^ 2) ∧
      (1 / 4 : ℝ) ≤
        ∫ ω, ‖condProbVec μ X Y (X ω) - alwaysWrongPredictor ytilde ε (X ω)‖ ^ 2 ∂μ := by
  have : NeZero k := ⟨by omega⟩
  have hmem : ∀ x, alwaysWrongPredictor ytilde ε x ∈ simplexSet k := fun x ↦
    alwaysWrongPredictor_mem_simplexSet hk ytilde hε0.le hε1 x
  have h1d : ∫ ω, (accuracyIndicator X Y (alwaysWrongPredictor ytilde ε) standardClassifier ω -
      standardConfidence (alwaysWrongPredictor ytilde ε (X ω))) ^ 2 ∂μ =
      (1 / (k : ℝ) + ε) ^ 2 := by
    have hae : (fun ω ↦ (accuracyIndicator X Y (alwaysWrongPredictor ytilde ε)
        standardClassifier ω -
        standardConfidence (alwaysWrongPredictor ytilde ε (X ω))) ^ 2) =ᵐ[μ]
        fun _ ↦ (1 / (k : ℝ) + ε) ^ 2 := by
      filter_upwards [hdet, hwrong] with ω hω_det hω_wrong
      rw [standardConfidence_alwaysWrongPredictor hk ytilde hε0 (X ω)]
      have hc : standardClassifier (alwaysWrongPredictor ytilde ε (X ω)) = ytilde (X ω) :=
        standardClassifier_alwaysWrongPredictor hk ytilde hε0 (X ω)
      have hacc : accuracyIndicator X Y (alwaysWrongPredictor ytilde ε) standardClassifier ω =
          0 := by
        rw [accuracyIndicator_def, hc, hω_det]
        exact ite_eq_right_iff.mpr fun h ↦ absurd h hω_wrong.symm
      rw [hacc, zero_sub, neg_sq]
    rw [integral_congr_ae hae, integral_const, probReal_univ, one_smul]
  have hfull : ∫ ω, ‖condProbVec μ X Y (X ω) - alwaysWrongPredictor ytilde ε (X ω)‖ ^ 2 ∂μ =
      (1 - (1 / (k : ℝ) - ε / ((k : ℝ) - 1))) ^ 2 + (1 / (k : ℝ) + ε) ^ 2 +
        ((k : ℝ) - 2) * (1 / (k : ℝ) - ε / ((k : ℝ) - 1)) ^ 2 := by
    have hcond := condProbVec_eq_oneHotSimplex_of_ae_eq μ hX hY.aemeasurable hystar hdet
    have hae : (fun ω ↦ ‖condProbVec μ X Y (X ω) -
        alwaysWrongPredictor ytilde ε (X ω)‖ ^ 2) =ᵐ[μ]
        fun _ ↦ (1 - (1 / (k : ℝ) - ε / ((k : ℝ) - 1))) ^ 2 + (1 / (k : ℝ) + ε) ^ 2 +
          ((k : ℝ) - 2) * (1 / (k : ℝ) - ε / ((k : ℝ) - 1)) ^ 2 := by
      filter_upwards [hcond, hwrong] with ω hω hne
      rw [hω, EuclideanSpace.real_norm_sq_eq]
      let a : Fin k := ystar (X ω)
      let b : Fin k := ytilde (X ω)
      have hab : a ≠ b := hne.symm
      have hb_mem : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ _⟩
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a),
        ← Finset.add_sum_erase (Finset.univ.erase a) _ hb_mem]
      have ha_term : (oneHotSimplex a a - alwaysWrongPredictor ytilde ε (X ω) a) ^ 2 =
          (1 - (1 / (k : ℝ) - ε / ((k : ℝ) - 1))) ^ 2 := by
        simp [a, b, hab]
      have hb_term : (oneHotSimplex a b - alwaysWrongPredictor ytilde ε (X ω) b) ^ 2 =
          (1 / (k : ℝ) + ε) ^ 2 := by
        simp [a, b, hab.symm]
        ring
      have hrest : ∑ i ∈ (Finset.univ.erase a).erase b,
          (oneHotSimplex a i - alwaysWrongPredictor ytilde ε (X ω) i) ^ 2 =
          ((k : ℝ) - 2) * (1 / (k : ℝ) - ε / ((k : ℝ) - 1)) ^ 2 := by
        have hcongr : ∑ i ∈ (Finset.univ.erase a).erase b,
            (oneHotSimplex a i - alwaysWrongPredictor ytilde ε (X ω) i) ^ 2 =
            ∑ _i ∈ (Finset.univ.erase a).erase b,
              (1 / (k : ℝ) - ε / ((k : ℝ) - 1)) ^ 2 := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hi_b : i ≠ b := (Finset.mem_erase.mp hi).1
          have hi_a : i ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
          simp [a, b, hi_a, hi_b]
          ring
        rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem hb_mem,
          Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
        congr 1
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
        norm_num
        ring
      simp only [PiLp.sub_apply]
      rw [ha_term, hb_term, hrest]
      ring
    rw [integral_congr_ae hae, integral_const, probReal_univ, one_smul]
  have hlb : (1 / 4 : ℝ) ≤
      ∫ ω, ‖condProbVec μ X Y (X ω) - alwaysWrongPredictor ytilde ε (X ω)‖ ^ 2 ∂μ := by
    rw [hfull]
    have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
    have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by linarith
    have hk_pos : (0 : ℝ) < k := by linarith
    have hlead : (1 / 2 : ℝ) ≤ 1 - (1 / (k : ℝ) - ε / ((k : ℝ) - 1)) := by
      have h1k : 1 / (k : ℝ) ≤ 1 / 2 :=
        one_div_le_one_div_of_le (by norm_num) hk2
      have hdiv : 0 ≤ ε / ((k : ℝ) - 1) := div_nonneg hε0.le hk1_pos.le
      linarith
    have hterm1 : (1 / 4 : ℝ) ≤ (1 - (1 / (k : ℝ) - ε / ((k : ℝ) - 1))) ^ 2 := by
      nlinarith
    have hterm2 : 0 ≤ (1 / (k : ℝ) + ε) ^ 2 := sq_nonneg _
    have hterm3 : 0 ≤ ((k : ℝ) - 2) * (1 / (k : ℝ) - ε / ((k : ℝ) - 1)) ^ 2 :=
      mul_nonneg (by linarith) (sq_nonneg _)
    linarith
  exact ⟨hmem, h1d, hfull, hlb⟩

/-- **Proposition `counterex` (`\eqref{msegap}`)**: along any sequence `k ≥ 2` with
`ε k ∈ (0, C / k]` and `ε k ≤ (k - 1)/k`, the 1D confidence loss is `O(1 / k^2)` (hence
`O(1 / k)` and vanishes as `k → ∞`), whereas the full multi-class MSE remains `≥ 1 / 4 = Ω(1)`. -/
theorem counterex {Ω α : ℕ → Type*}
    [∀ k, MeasurableSpace (Ω k)] [∀ k, MeasurableSpace (α k)]
    (μ : ∀ k, 2 ≤ k → Measure (Ω k))
    [∀ k (hk : 2 ≤ k), IsProbabilityMeasure (μ k hk)]
    (X : ∀ k, 2 ≤ k → Ω k → α k) (hX : ∀ k (hk : 2 ≤ k), Measurable (X k hk))
    (Y : ∀ k, 2 ≤ k → Ω k → Fin k) (hY : ∀ k (hk : 2 ≤ k), Measurable (Y k hk))
    (ystar ytilde : ∀ k, 2 ≤ k → α k → Fin k)
    (hystar : ∀ k (hk : 2 ≤ k), Measurable (ystar k hk))
    {C : ℝ} (ε : ℕ → ℝ)
    (hε_pos : ∀ k, 2 ≤ k → 0 < ε k)
    (hε_le : ∀ k, 2 ≤ k → ε k ≤ ((k : ℝ) - 1) / k)
    (hε_rate : ∀ k, 2 ≤ k → ε k ≤ C / k)
    (hdet : ∀ k (hk : 2 ≤ k), ∀ᵐ ω ∂(μ k hk), Y k hk ω = ystar k hk (X k hk ω))
    (hwrong : ∀ k (hk : 2 ≤ k), ∀ᵐ ω ∂(μ k hk), ytilde k hk (X k hk ω) ≠ ystar k hk (X k hk ω)) :
    (∀ k (hk : 2 ≤ k),
      have : NeZero k := ⟨by omega⟩
      (∀ x, alwaysWrongPredictor (ytilde k hk) (ε k) x ∈ simplexSet k) ∧
      ∫ ω, (accuracyIndicator (X k hk) (Y k hk) (alwaysWrongPredictor (ytilde k hk) (ε k))
          standardClassifier ω -
          standardConfidence
            (alwaysWrongPredictor (ytilde k hk) (ε k) (X k hk ω))) ^ 2 ∂(μ k hk) ≤
        (1 + C) ^ 2 / (k : ℝ) ^ 2 ∧
      (1 / 4 : ℝ) ≤
        ∫ ω, ‖condProbVec (μ k hk) (X k hk) (Y k hk) (X k hk ω) -
          alwaysWrongPredictor (ytilde k hk) (ε k) (X k hk ω)‖ ^ 2 ∂(μ k hk)) ∧
    Tendsto (fun k : ℕ ↦
      if hk : 2 ≤ k then
        ∫ ω, (accuracyIndicator (X k hk) (Y k hk) (alwaysWrongPredictor (ytilde k hk) (ε k))
            (by have : NeZero k := ⟨by omega⟩; exact standardClassifier) ω -
            (by have : NeZero k := ⟨by omega⟩
                exact standardConfidence
                  (alwaysWrongPredictor (ytilde k hk) (ε k) (X k hk ω)))) ^ 2
          ∂(μ k hk)
      else 0) atTop (𝓝 0) := by
  have hpoint : ∀ k (hk : 2 ≤ k),
      have : NeZero k := ⟨by omega⟩
      (∀ x, alwaysWrongPredictor (ytilde k hk) (ε k) x ∈ simplexSet k) ∧
      ∫ ω, (accuracyIndicator (X k hk) (Y k hk) (alwaysWrongPredictor (ytilde k hk) (ε k))
          standardClassifier ω -
          standardConfidence
            (alwaysWrongPredictor (ytilde k hk) (ε k) (X k hk ω))) ^ 2 ∂(μ k hk) ≤
        (1 + C) ^ 2 / (k : ℝ) ^ 2 ∧
      (1 / 4 : ℝ) ≤
        ∫ ω, ‖condProbVec (μ k hk) (X k hk) (Y k hk) (X k hk ω) -
          alwaysWrongPredictor (ytilde k hk) (ε k) (X k hk ω)‖ ^ 2 ∂(μ k hk) := by
    intro k hk
    have hex := counterex_exact (μ k hk) (hX k hk) hk (hY k hk) (hystar k hk)
      (hε_pos k hk) (hε_le k hk) (hdet k hk) (hwrong k hk)
    refine ⟨hex.1, ?_, hex.2.2.2⟩
    rw [hex.2.1]
    have hsum : 1 / (k : ℝ) + ε k ≤ (1 + C) / (k : ℝ) := by
      have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
      calc 1 / (k : ℝ) + ε k ≤ 1 / (k : ℝ) + C / (k : ℝ) := by linarith [hε_rate k hk]
        _ = (1 + C) / (k : ℝ) := by ring
    have hnonneg : 0 ≤ 1 / (k : ℝ) + ε k := by positivity [hε_pos k hk]
    calc (1 / (k : ℝ) + ε k) ^ 2 ≤ ((1 + C) / (k : ℝ)) ^ 2 :=
          sq_le_sq' (by linarith) hsum
      _ = (1 + C) ^ 2 / (k : ℝ) ^ 2 := by ring
  refine ⟨hpoint, ?_⟩
  have hupper : Tendsto (fun k : ℕ ↦ (1 + C) ^ 2 / (k : ℝ) ^ 2) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k : ℕ ↦ (k : ℝ)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp
      tendsto_natCast_atTop_atTop
    simpa [div_eq_mul_inv] using (tendsto_const_nhds.mul (h1.pow 2))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with k hk
    simp only [hk, ↓reduceDIte]
    exact integral_nonneg fun _ ↦ sq_nonneg _
  · filter_upwards [eventually_ge_atTop 2] with k hk
    simp only [hk, ↓reduceDIte]
    exact (hpoint k hk).2.1

/-- Uniform probability distribution (`1 / 2` on each outcome) over `Bool`. -/
lemma isProbDist_uniformBool : IsProbDist (fun _ : Bool ↦ (1 / 2 : ℝ)) :=
  isProbDist_iff.mpr ⟨fun _ ↦ by norm_num, by simp⟩

/-- Non-vacuity witness for `counterex` on the non-degenerate uniform probability space over
`Bool` (`Ω k = α k = Bool`) with two equiprobable classes `0, 1 ∈ Fin k` for `k ≥ 2` and
`ε k = 1 / (2 * k)`. -/
theorem counterex_nonvacuous :
    (∀ k (hk : 2 ≤ k),
      have : NeZero k := ⟨by omega⟩
      let X : Bool → Bool := id
      let Y : Bool → Fin k := fun b ↦ if b then ⟨0, by omega⟩ else ⟨1, by omega⟩
      let ytilde : Bool → Fin k := fun b ↦ if b then ⟨1, by omega⟩ else ⟨0, by omega⟩
      let ε : ℝ := 1 / (2 * (k : ℝ))
      (∀ x, alwaysWrongPredictor ytilde ε x ∈ simplexSet k) ∧
      ∫ ω, (accuracyIndicator X Y (alwaysWrongPredictor ytilde ε)
          standardClassifier ω -
          standardConfidence (alwaysWrongPredictor ytilde ε (X ω))) ^ 2
          ∂(isProbDist_uniformBool.toPMF.toMeasure) ≤
        (1 + (1 : ℝ)) ^ 2 / (k : ℝ) ^ 2 ∧
      (1 / 4 : ℝ) ≤
        ∫ ω, ‖condProbVec isProbDist_uniformBool.toPMF.toMeasure X Y (X ω) -
          alwaysWrongPredictor ytilde ε (X ω)‖ ^ 2
          ∂(isProbDist_uniformBool.toPMF.toMeasure)) ∧
    Tendsto (fun k : ℕ ↦
      if hk : 2 ≤ k then
        let X : Bool → Bool := id
        let Y : Bool → Fin k := fun b ↦ if b then ⟨0, by omega⟩ else ⟨1, by omega⟩
        let ytilde : Bool → Fin k := fun b ↦ if b then ⟨1, by omega⟩ else ⟨0, by omega⟩
        let ε : ℝ := 1 / (2 * (k : ℝ))
        ∫ ω, (accuracyIndicator X Y (alwaysWrongPredictor ytilde ε)
            (by have : NeZero k := ⟨by omega⟩; exact standardClassifier) ω -
            (by have : NeZero k := ⟨by omega⟩
                exact standardConfidence (alwaysWrongPredictor ytilde ε (X ω)))) ^ 2
          ∂(isProbDist_uniformBool.toPMF.toMeasure)
      else 0) atTop (𝓝 0) := by
  refine counterex (Ω := fun _ ↦ Bool) (α := fun _ ↦ Bool)
    (fun _ _ ↦ isProbDist_uniformBool.toPMF.toMeasure)
    (fun _ _ ↦ id) (fun _ _ ↦ measurable_id)
    (fun k hk b ↦ if b then ⟨0, by omega⟩ else ⟨1, by omega⟩) (fun _ _ ↦ Measurable.of_discrete)
    (fun k hk b ↦ if b then ⟨0, by omega⟩ else ⟨1, by omega⟩)
    (fun k hk b ↦ if b then ⟨1, by omega⟩ else ⟨0, by omega⟩)
    (fun _ _ ↦ Measurable.of_discrete)
    (C := 1) (fun k ↦ 1 / (2 * (k : ℝ)))
    (fun k hk ↦ ?_) (fun k hk ↦ ?_) (fun k hk ↦ ?_)
    (fun _ _ ↦ ae_of_all _ fun _ ↦ rfl) (fun k hk ↦ ae_of_all _ fun b ↦ ?_)
  · have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    positivity
  · have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
    rw [div_le_div_iff₀ (by positivity) hk_pos]
    nlinarith
  · have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    rw [div_le_div_iff₀ (by positivity) hk_pos]
    nlinarith
  · cases b <;> simp [Fin.ext_iff]

end AlwaysWrong

end Papers.arxiv_2406_04068
