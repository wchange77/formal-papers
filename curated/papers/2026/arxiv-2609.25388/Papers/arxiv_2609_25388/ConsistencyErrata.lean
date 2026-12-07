module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xuelin Yang, Baihe Huang, Yilong Hou, Guido
   Imbens, Michael I. Jordan, "PICPIs: Prediction-Interval-Conditional Prediction Intervals",
   arXiv:2609.25388 (v2), https://arxiv.org/abs/2609.25388. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Prod
public import Papers.arxiv_2609_25388.Consistency

/-!
# Consistency Non-Vacuity Witness and Source Discrepancy Counterexamples

This module establishes joint non-vacuity of the main consistency theorem `consistency_prediction`
on a genuine non-degenerate model (`X ~ Unif([0, 1])`, `Y | X = x ~ Ber(x)`, `p*(X) = p(X) = X`)
and formalizes two counterexamples documenting discrepancies in `arXiv:2609.25388v2`:

- **Non-vacuity (`consistency_prediction_nonvacuous`)**: constructs the explicit 11-fold product
  probability measure `(Unif([0, 1]) × Unif([0, 1]))^{⊗ 11}` with `n = 10`, `λ = 1`, `ε = 1 / 100`,
  and `δ = δ₁ = 1 / 2`, verifying every hypothesis of `consistency_prediction`.
- **Boundary-mode necessity (`unrelaxed_calibrationPopulation_empty_of_zero_outcome`,
  `unrelaxed_calibrationPopulation_violates_consistency`)**: shows that unrelaxed main-text
  `calibrationPopulation` returns `∅` when `Y ≡ 0`, failing Theorem 3.2 unless boundary relaxation
  `calibrationPopulationBoundary` is used (as in the Appendix A proof of Theorem 3.2).
- **Literal Eq. (7) logarithmic factor (`eq_width_function_vanishes_at_delta_one`,
  `eq_width_function_false_of_const`)**: shows that replacing `log(6 / δ₁)` by `log(1 / δ₁)` in
  Eq. (7) (`sections/4-consistency.tex`) causes the bound to vanish at `δ₁ = 1` and fail
  Theorem 3.2 for every candidate constant `c₀ : ℝ` at `δ₁ ∈ (0, 1)` sufficiently close to `1`.

## Main declarations

- `Papers.arxiv_2609_25388.consistency_prediction_nonvacuous`: non-vacuity witness on
  `Unif([0, 1]) × Ber(X)`.
- `Papers.arxiv_2609_25388.unrelaxed_calibrationPopulation_empty_of_zero_outcome`,
  `Papers.arxiv_2609_25388.unrelaxed_calibrationPopulation_violates_consistency`: unrelaxed
  Algorithm 1 counterexamples.
- `Papers.arxiv_2609_25388.eq_width_function_vanishes_at_delta_one`,
  `Papers.arxiv_2609_25388.eq_width_function_false_of_const`: counterexamples to literal
  `log(1 / δ₁)` in Eq. (7).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Finset
open scoped ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2609_25388

section ConsistencyErrata

private def unifUnitMeasure : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)

private def unifBerBaseMeasure : Measure (ℝ × ℝ) := unifUnitMeasure.prod unifUnitMeasure

private lemma unifUnitMeasure_isProbability : IsProbabilityMeasure unifUnitMeasure :=
  isLambdaRegular_id_restrict_Icc.1

private lemma unifBerBaseMeasure_isProbability : IsProbabilityMeasure unifBerBaseMeasure :=
  @Measure.prod.instIsProbabilityMeasure _ _ _ _ unifUnitMeasure unifUnitMeasure
    unifUnitMeasure_isProbability unifUnitMeasure_isProbability

private lemma unifUnitMeasure_setIntegral_id {A : Set ℝ} (hA : MeasurableSet A) :
    ∫ x in A, x ∂unifUnitMeasure =
      ∫ x in A, (∫ u, (if u ≤ x then (1 : ℝ) else 0) ∂unifUnitMeasure) ∂unifUnitMeasure := by
  have : IsProbabilityMeasure unifUnitMeasure := unifUnitMeasure_isProbability
  refine setIntegral_congr_ae hA ?_
  have h_ae : ∀ᵐ x ∂unifUnitMeasure, x ∈ Set.Icc (0 : ℝ) 1 := ae_restrict_mem measurableSet_Icc
  filter_upwards [h_ae] with x hx _hxA
  have h_eq : (fun u : ℝ ↦ if u ≤ x then (1 : ℝ) else 0) =
      (Set.Iic x).indicator (fun _ ↦ (1 : ℝ)) := by
    ext u; by_cases hu : u ≤ x <;> simp [Set.indicator, hu]
  have h_inter : Set.Iic x ∩ Set.Icc (0 : ℝ) 1 = Set.Icc 0 x := by
    ext u
    simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]
    exact ⟨fun ⟨hux, h0u, _⟩ ↦ ⟨h0u, hux⟩, fun ⟨h0u, hux⟩ ↦ ⟨hux, h0u, hux.trans hx.2⟩⟩
  rw [h_eq, integral_indicator measurableSet_Iic, setIntegral_const, smul_eq_mul, mul_one,
    unifUnitMeasure, measureReal_restrict_apply measurableSet_Iic, h_inter,
    Real.volume_real_Icc_of_le hx.1, sub_zero]

private lemma unifBerBaseMeasure_ae_condExp :
    unifBerBaseMeasure[fun z : ℝ × ℝ ↦ if z.2 ≤ z.1 then (1 : ℝ) else 0 |
      MeasurableSpace.comap Prod.fst inferInstance] =ᵐ[unifBerBaseMeasure]
        fun z : ℝ × ℝ ↦ z.1 := by
  have : IsProbabilityMeasure unifUnitMeasure := unifUnitMeasure_isProbability
  have : IsProbabilityMeasure unifBerBaseMeasure := unifBerBaseMeasure_isProbability
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq measurable_fst.comap_le ?_ ?_ ?_ ?_
  · refine Integrable.of_mem_Icc 0 1 ?_ (Filter.Eventually.of_forall fun z ↦ by split_ifs <;> simp)
    exact (Measurable.ite (measurableSet_le measurable_snd measurable_fst)
      measurable_const measurable_const).aemeasurable
  · rintro _ ⟨A, _hA, rfl⟩ _
    have h_ae : ∀ᵐ z ∂(unifBerBaseMeasure.restrict (Prod.fst ⁻¹' A)), z.1 ∈ Set.Icc (0 : ℝ) 1 := by
      refine ae_restrict_of_ae ?_
      exact (MeasureTheory.measurePreserving_fst (μ := unifUnitMeasure)
        (ν := unifUnitMeasure)).quasiMeasurePreserving.ae (ae_restrict_mem measurableSet_Icc)
    exact Integrable.of_mem_Icc 0 1
      (show AEMeasurable (fun z : ℝ × ℝ ↦ z.1) _ from measurable_fst.aemeasurable)
      h_ae
  · rintro _ ⟨A, hA, rfl⟩ _
    have h_pre : Prod.fst ⁻¹' A = A ×ˢ (Set.univ : Set ℝ) := by ext z; simp
    rw [h_pre]
    have hf_int : IntegrableOn (fun z : ℝ × ℝ ↦ z.1) (A ×ˢ Set.univ) unifBerBaseMeasure := by
      have h_ae : ∀ᵐ z ∂unifBerBaseMeasure, z.1 ∈ Set.Icc (0 : ℝ) 1 :=
        (MeasureTheory.measurePreserving_fst (μ := unifUnitMeasure)
          (ν := unifUnitMeasure)).quasiMeasurePreserving.ae (ae_restrict_mem measurableSet_Icc)
      exact (Integrable.of_mem_Icc 0 1
        (show AEMeasurable (fun z : ℝ × ℝ ↦ z.1) _ from measurable_fst.aemeasurable)
        h_ae).integrableOn
    have hg_int : IntegrableOn (fun z : ℝ × ℝ ↦ if z.2 ≤ z.1 then (1 : ℝ) else 0)
        (A ×ˢ Set.univ) unifBerBaseMeasure :=
      (Integrable.of_mem_Icc 0 1
        (Measurable.ite (measurableSet_le measurable_snd measurable_fst)
          measurable_const measurable_const).aemeasurable
        (Filter.Eventually.of_forall fun z ↦ by split_ifs <;> simp)).integrableOn
    rw [unifBerBaseMeasure, setIntegral_prod _ hf_int, setIntegral_prod _ hg_int]
    simp_rw [setIntegral_univ]
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
    rw [unifUnitMeasure_setIntegral_id hA]
  · exact (measurable_id.comp (comap_measurable Prod.fst)).stronglyMeasurable.aestronglyMeasurable

private lemma uniformBernoulli_ten_sample_bound :
    (1 / Real.sqrt 2) * (1 : ℝ)⁻¹ * Real.log (3 * (10 : ℝ) / (1 / 2 : ℝ)) ≤ (10 : ℝ) := by
  have h1_le_sqrt : (1 : ℝ) ≤ Real.sqrt 2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by norm_num)
  have h_inv_le : 1 / Real.sqrt 2 ≤ 1 := div_le_one_of_le₀ h1_le_sqrt (Real.sqrt_nonneg 2)
  have h60_lt : (3 * (10 : ℝ) / (1 / 2 : ℝ)) < Real.exp 5 := by
    have h_e : (2.71 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have h_pow : (2.71 : ℝ) ^ 5 < (Real.exp 1) ^ 5 := by gcongr
    rw [← Real.exp_nat_mul] at h_pow
    norm_num at h_pow ⊢
    linarith
  have h_log_lt : Real.log (3 * (10 : ℝ) / (1 / 2 : ℝ)) < 5 := by
    have h := Real.log_lt_log (by norm_num) h60_lt
    rwa [Real.log_exp] at h
  have h_log_nn : 0 ≤ Real.log (3 * (10 : ℝ) / (1 / 2 : ℝ)) :=
    Real.log_nonneg (by norm_num)
  have h_eq : (1 / Real.sqrt 2) * (1 : ℝ)⁻¹ * Real.log (3 * (10 : ℝ) / (1 / 2 : ℝ)) =
      (1 / Real.sqrt 2) * Real.log (3 * (10 : ℝ) / (1 / 2 : ℝ)) := by norm_num
  rw [h_eq]
  have h_prod : (1 / Real.sqrt 2) * Real.log (3 * (10 : ℝ) / (1 / 2 : ℝ)) ≤ 1 * 5 :=
    mul_le_mul h_inv_le h_log_lt.le h_log_nn (by norm_num)
  linarith

private lemma uniformBernoulli_witness_hypotheses :
    let Ω := Fin 11 → ℝ × ℝ
    let μ : Measure Ω := Measure.pi fun _ ↦ unifBerBaseMeasure
    let p : ℝ → ℝ := id
    let X : Ω → ℝ := fun ω ↦ (ω (Fin.last 10)).1
    let Y : Ω → ℝ := fun ω ↦ if (ω (Fin.last 10)).2 ≤ (ω (Fin.last 10)).1 then 1 else 0
    let X_sample : Fin 10 → Ω → ℝ := fun k ω ↦ (ω k.castSucc).1
    let Y_sample : Fin 10 → Ω → ℝ := fun k ω ↦ if (ω k.castSucc).2 ≤ (ω k.castSucc).1 then 1 else 0
    IsProbabilityMeasure μ ∧
      Measurable p ∧ Measurable X ∧ MeasurableSet {ω | Y ω = 1} ∧
      (∀ᵐ ω ∂μ, Y ω = 0 ∨ Y ω = 1) ∧
      (μ[Y | MeasurableSpace.comap X inferInstance] =ᵐ[μ] fun ω ↦ p (X ω)) ∧
      (∀ k, Measurable fun ω ↦ (X_sample k ω, Y_sample k ω)) ∧
      iIndepFun (fun k ω ↦ (X_sample k ω, Y_sample k ω)) μ ∧
      (∀ k, IdentDistrib (fun ω ↦ (X_sample k ω, Y_sample k ω)) (fun ω ↦ (X ω, Y ω)) μ μ) ∧
      IsLambdaRegular μ (fun ω ↦ p (X ω)) 1 ∧
      ∫ ω, |p (X ω) - p (X ω)| ∂μ ≤ (1 / 100 : ℝ) ∧
      (1 / Real.sqrt 2) * (1 : ℝ)⁻¹ * Real.log (3 * (10 : ℝ) / (1 / 2 : ℝ)) ≤ (10 : ℝ) := by
  have : IsProbabilityMeasure unifUnitMeasure := unifUnitMeasure_isProbability
  have : IsProbabilityMeasure unifBerBaseMeasure := unifBerBaseMeasure_isProbability
  let Ω := Fin 11 → ℝ × ℝ
  let μ : Measure Ω := Measure.pi fun _ ↦ unifBerBaseMeasure
  have : IsProbabilityMeasure μ := Measure.pi.instIsProbabilityMeasure _
  let p : ℝ → ℝ := id
  let X : Ω → ℝ := fun ω ↦ (ω (Fin.last 10)).1
  let Y : Ω → ℝ := fun ω ↦ if (ω (Fin.last 10)).2 ≤ (ω (Fin.last 10)).1 then 1 else 0
  let X_sample : Fin 10 → Ω → ℝ := fun k ω ↦ (ω k.castSucc).1
  let Y_sample : Fin 10 → Ω → ℝ := fun k ω ↦ if (ω k.castSucc).2 ≤ (ω k.castSucc).1 then 1 else 0
  have hX_meas : Measurable X := measurable_fst.comp (measurable_pi_apply _)
  have hY_meas_fn : Measurable Y :=
    Measurable.ite (measurableSet_le (measurable_snd.comp (measurable_pi_apply _))
      (measurable_fst.comp (measurable_pi_apply _))) measurable_const measurable_const
  have hY_meas : MeasurableSet {ω | Y ω = 1} := (measurableSet_singleton 1).preimage hY_meas_fn
  have hY_bin : ∀ᵐ ω ∂μ, Y ω = 0 ∨ Y ω = 1 :=
    Filter.Eventually.of_forall fun ω ↦ by dsimp [Y]; split_ifs <;> simp
  have h_mp_last := MeasureTheory.measurePreserving_eval (fun _ : Fin 11 ↦ unifBerBaseMeasure)
    (Fin.last 10)
  have h_tower : μ[Y | MeasurableSpace.comap X inferInstance] =ᵐ[μ] fun ω ↦ p (X ω) := by
    symm
    refine ae_eq_condExp_of_forall_setIntegral_eq hX_meas.comap_le ?_ ?_ ?_ ?_
    · exact Integrable.of_mem_Icc 0 1 hY_meas_fn.aemeasurable
        (hY_bin.mono fun ω hω ↦ by rcases hω with h | h <;> simp [h])
    · rintro _ ⟨A, _hA, rfl⟩ _
      have h_ae : ∀ᵐ ω ∂μ, X ω ∈ Set.Icc (0 : ℝ) 1 := by
        have h_fst := (MeasureTheory.measurePreserving_fst (μ := unifUnitMeasure)
          (ν := unifUnitMeasure)).quasiMeasurePreserving.ae (ae_restrict_mem measurableSet_Icc)
        exact h_mp_last.quasiMeasurePreserving.ae h_fst
      exact (Integrable.of_mem_Icc 0 1 hX_meas.aemeasurable h_ae).integrableOn
    · rintro _ ⟨A, hA, rfl⟩ _
      have h_pre_A : Function.eval (Fin.last 10) ⁻¹' (Prod.fst ⁻¹' A) = X ⁻¹' A := rfl
      have h_lhs : ∫ ω in X ⁻¹' A, p (X ω) ∂μ =
          ∫ z in Prod.fst ⁻¹' A, z.1 ∂unifBerBaseMeasure := by
        have h_set_int := setIntegral_map (μ := μ) (g := Function.eval (Fin.last 10))
          (f := fun z : ℝ × ℝ ↦ z.1) (s := Prod.fst ⁻¹' A) (hA.preimage measurable_fst)
          measurable_fst.aestronglyMeasurable (measurable_pi_apply _).aemeasurable
        rw [h_mp_last.map_eq, h_pre_A] at h_set_int
        have h_fn : (fun ω : Ω ↦ (Function.eval (Fin.last 10) ω).1) = fun ω ↦ p (X ω) := rfl
        rw [h_fn] at h_set_int
        exact h_set_int.symm
      have h_rhs : ∫ ω in X ⁻¹' A, Y ω ∂μ =
          ∫ z in Prod.fst ⁻¹' A, (if z.2 ≤ z.1 then (1 : ℝ) else 0) ∂unifBerBaseMeasure := by
        have h_set_int := setIntegral_map (μ := μ) (g := Function.eval (Fin.last 10))
          (f := fun z : ℝ × ℝ ↦ if z.2 ≤ z.1 then (1 : ℝ) else 0)
          (s := Prod.fst ⁻¹' A) (hA.preimage measurable_fst)
          (Measurable.ite (measurableSet_le measurable_snd measurable_fst)
            measurable_const measurable_const).aestronglyMeasurable
          (measurable_pi_apply _).aemeasurable
        rw [h_mp_last.map_eq, h_pre_A] at h_set_int
        have h_fn : (fun ω : Ω ↦ if (Function.eval (Fin.last 10) ω).2 ≤
            (Function.eval (Fin.last 10) ω).1 then (1 : ℝ) else 0) = Y := rfl
        rw [h_fn] at h_set_int
        exact h_set_int.symm
      rw [h_lhs, h_rhs]
      have h_ce := unifBerBaseMeasure_ae_condExp
      have hA_comap : MeasurableSet[MeasurableSpace.comap (Prod.fst : ℝ × ℝ → ℝ) inferInstance]
          ((Prod.fst : ℝ × ℝ → ℝ) ⁻¹' A) := ⟨A, hA, rfl⟩
      have h_int_cond := setIntegral_condExp (μ := unifBerBaseMeasure) measurable_fst.comap_le
        (Integrable.of_mem_Icc (X := fun z : ℝ × ℝ ↦ if z.2 ≤ z.1 then (1 : ℝ) else 0) 0 1
          (Measurable.ite (measurableSet_le measurable_snd measurable_fst)
            measurable_const measurable_const).aemeasurable
          (Filter.Eventually.of_forall fun z ↦ by split_ifs <;> simp))
        hA_comap
      rw [← h_int_cond]
      exact setIntegral_congr_ae (measurable_fst.comap_le _ hA_comap)
        (h_ce.symm.mono fun _ hω _ ↦ hω)
    · exact (measurable_id.comp (comap_measurable X)).stronglyMeasurable.aestronglyMeasurable
  have h_sample_meas : ∀ k : Fin 10, Measurable fun ω ↦ (X_sample k ω, Y_sample k ω) := by
    intro k
    exact (measurable_fst.comp (measurable_pi_apply _)).prodMk
      (Measurable.ite (measurableSet_le (measurable_snd.comp (measurable_pi_apply _))
        (measurable_fst.comp (measurable_pi_apply _))) measurable_const measurable_const)
  have h_indep : iIndepFun (fun k ω ↦ (X_sample k ω, Y_sample k ω)) μ := by
    have h_eval : iIndepFun (fun i (ω : Ω) ↦ ω i) μ :=
      ProbabilityTheory.iIndepFun_pi (fun _ ↦ measurable_id.aemeasurable)
    have h_pre : iIndepFun (fun (k : Fin 10) (ω : Ω) ↦ ω k.castSucc) μ :=
      h_eval.precomp (Fin.castSucc_injective 10)
    exact h_pre.comp (fun _ z ↦ (z.1, if z.2 ≤ z.1 then (1 : ℝ) else 0))
      (fun _ ↦ measurable_fst.prodMk
        (Measurable.ite (measurableSet_le measurable_snd measurable_fst)
          measurable_const measurable_const))
  have h_ident : ∀ k : Fin 10,
      IdentDistrib (fun ω ↦ (X_sample k ω, Y_sample k ω)) (fun ω ↦ (X ω, Y ω)) μ μ := by
    intro k
    have h_eval : ∀ j : Fin 11, IdentDistrib (fun ω : Ω ↦ ω j) id μ unifBerBaseMeasure := by
      intro j
      refine ⟨(measurable_pi_apply j).aemeasurable, measurable_id.aemeasurable, ?_⟩
      simpa using (MeasureTheory.measurePreserving_eval (fun _ : Fin 11 ↦ unifBerBaseMeasure)
        j).map_eq
    have h_same : IdentDistrib (fun ω : Ω ↦ ω k.castSucc) (fun ω ↦ ω (Fin.last 10)) μ μ :=
      (h_eval k.castSucc).trans (h_eval (Fin.last 10)).symm
    exact h_same.comp (measurable_fst.prodMk
      (Measurable.ite (measurableSet_le measurable_snd measurable_fst)
        measurable_const measurable_const))
  have h_reg : IsLambdaRegular μ (fun ω ↦ p (X ω)) 1 := by
    have h_mp_X : MeasurePreserving (fun ω : Ω ↦ p (X ω)) μ unifUnitMeasure := by
      have h_fst_mp : MeasurePreserving Prod.fst unifBerBaseMeasure unifUnitMeasure :=
        MeasureTheory.measurePreserving_fst
      exact h_fst_mp.comp h_mp_last
    refine ⟨h_mp_X.quasiMeasurePreserving.ae (ae_restrict_mem measurableSet_Icc), ?_⟩
    intro A hA hA_sub
    have h_mr : μ.real ((fun ω ↦ p (X ω)) ⁻¹' A) = unifUnitMeasure.real A :=
      congrArg ENNReal.toReal (h_mp_X.measure_preimage hA.nullMeasurableSet)
    rw [one_mul, h_mr, unifUnitMeasure, measureReal_restrict_apply hA,
      inter_eq_self_of_subset_left hA_sub]
  have h_err : ∫ ω, |p (X ω) - p (X ω)| ∂μ ≤ (1 / 100 : ℝ) := by
    simp only [sub_self, abs_zero, integral_zero]
    norm_num
  exact ⟨‹_›, measurable_id, hX_meas, hY_meas, hY_bin, h_tower, h_sample_meas, h_indep, h_ident,
    h_reg, h_err, uniformBernoulli_ten_sample_bound⟩

/-- Non-trivial joint non-vacuity witness for `consistency_prediction`: on the product
probability space `μ = (Unif([0, 1]) × Unif([0, 1]))^{⊗ 11}` with `X ~ Unif([0, 1])`,
`Y | X = x ~ Ber(x)`, `p(x) = p*(x) = x`, `λ = 1`, `ε = 1 / 100`, `n = 10`, and
`δ = δ₁ = 1 / 2`, every hypothesis of `consistency_prediction` holds simultaneously. -/
theorem consistency_prediction_nonvacuous :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (p p_star : ℝ → ℝ) (X : Ω → ℝ) (Y : Ω → ℝ)
      (X_sample : Fin 10 → Ω → ℝ) (Y_sample : Fin 10 → Ω → ℝ) (lam ε δ δ₁ : ℝ),
      Measurable p ∧ Measurable X ∧ MeasurableSet {ω | Y ω = 1} ∧
      (∀ᵐ ω ∂μ, Y ω = 0 ∨ Y ω = 1) ∧
      (μ[Y | MeasurableSpace.comap X inferInstance] =ᵐ[μ] fun ω ↦ p_star (X ω)) ∧
      (∀ k, Measurable fun ω ↦ (X_sample k ω, Y_sample k ω)) ∧
      iIndepFun (fun k ω ↦ (X_sample k ω, Y_sample k ω)) μ ∧
      (∀ k, IdentDistrib (fun ω ↦ (X_sample k ω, Y_sample k ω)) (fun ω ↦ (X ω, Y ω)) μ μ) ∧
      0 < lam ∧ IsLambdaRegular μ (fun ω ↦ p (X ω)) lam ∧
      0 ≤ ε ∧ 0 < δ ∧ 0 < δ₁ ∧
      ∫ ω, |p_star (X ω) - p (X ω)| ∂μ ≤ ε ∧
      (1 / Real.sqrt 2) * lam⁻¹ * Real.log (3 * (10 : ℝ) / δ) ≤ (10 : ℝ) ∧
      1 - δ ≤ μ.real {ω | 1 - δ₁ ≤ μ.real {ω' | ∃ ab ∈
        calibrationPopulationBoundary (consistencyGridSize lam ε δ δ₁ 10) δ p
          (fun k ↦ X_sample k ω) (fun k ↦ Y_sample k ω),
          ab.2 - ab.1 ≤ widthBoundSharp lam ε δ δ₁ 10 ∧ p (X ω') ∈ Set.Icc ab.1 ab.2}} := by
  have hw := uniformBernoulli_witness_hypotheses
  rcases hw with ⟨hμ_prob, hp, hX, hY_meas, hY_bin, h_tower, h_sm, h_ind, h_id, h_reg, h_err,
    h_samp⟩
  refine ⟨Fin 11 → ℝ × ℝ, inferInstance, Measure.pi fun _ ↦ unifBerBaseMeasure, hμ_prob,
    id, id, _, _, _, _, 1, 1 / 100, 1 / 2, 1 / 2,
    hp, hX, hY_meas, hY_bin, h_tower, h_sm, h_ind, h_id, by norm_num, h_reg,
    by norm_num, by norm_num, by norm_num, h_err, h_samp, ?_⟩
  exact consistency_prediction (by omega) hp hX hY_meas hY_bin h_tower h_sm h_ind h_id
    (by norm_num) h_reg (by norm_num) (by norm_num) (by norm_num) h_err h_samp

/-- Unrelaxed main-text `calibrationPopulation` (`\label{alg:calibration_population}` without
boundary indicator relaxation) returns `∅` whenever `Y = 0` everywhere, `K ≥ 1`, and
`0 < δ < 1`. -/
theorem unrelaxed_calibrationPopulation_empty_of_zero_outcome
    {𝒳 : Type*} {n K : ℕ} (hK : 1 ≤ K) {δ : ℝ} (hδ_pos : 0 < δ) (hδ_lt : δ < 1)
    (p : 𝒳 → ℝ) (x : Fin n → 𝒳) :
    calibrationPopulation K δ p x (fun _ ↦ 0) = ∅ := by
  classical
  ext ab
  simp only [mem_calibrationPopulation_iff, Finset.notMem_empty, iff_false, not_and]
  intro hab_grid h_acc
  rw [acceptsPopulation_def] at h_acc
  rcases h_acc with ⟨hN_pos, hL, _hR⟩
  have h_sum0 : empiricalLabelSum p x (fun _ ↦ (0 : ℝ)) (Set.Icc ab.1 ab.2) = 0 := by
    rw [empiricalLabelSum_eq_sum_indicator]; simp
  have h_mean0 : empiricalLabelMean p x (fun _ ↦ (0 : ℝ)) (Set.Icc ab.1 ab.2) = 0 := by
    rw [empiricalLabelMean_def, h_sum0, zero_div]
  have hK2 : (1 : ℝ) < (K : ℝ) ^ 2 / δ := by
    have hK1 : (1 : ℝ) ≤ (K : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ K := Nat.one_le_cast.mpr hK
      nlinarith
    exact (one_lt_div hδ_pos).mpr (lt_of_lt_of_le hδ_lt hK1)
  have hm_pos : 0 < hoeffdingMargin K δ (empiricalCount p x (Set.Icc ab.1 ab.2)) := by
    rw [hoeffdingMargin_def]
    have hlog : 0 < Real.log ((K : ℝ) ^ 2 / δ) := Real.log_pos hK2
    have hN_pos_r : (0 : ℝ) < empiricalCount p x (Set.Icc ab.1 ab.2) := Nat.cast_pos.mpr hN_pos
    positivity
  have ha0 : 0 ≤ ab.1 := (fst_lt_snd_of_mem_gridCandidates hK hab_grid).1
  rw [h_mean0] at hL
  linarith

/-- Boundary-mode counterexample motivating `calibrationPopulationBoundary` in
`\label{thm:consistency-prediction}`: on `X ~ Unif([0, 1])`, `Y ≡ 0`, `p(x) = x` (`1`-regular),
`ε = 1` (`𝔼[|0 - X|] ≤ 1`), `n = 10`, and `δ = δ₁ = 1 / 2`, every hypothesis of
Theorem `\label{thm:consistency-prediction}` holds (`K = 1`), yet unrelaxed `calibrationPopulation`
produces `∅` and zero coverage (`0 < 1 - δ = 1 / 2`). -/
theorem unrelaxed_calibrationPopulation_violates_consistency :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (p p_star : ℝ → ℝ) (X : Ω → ℝ) (Y : Ω → ℝ)
      (X_sample : Fin 10 → Ω → ℝ) (Y_sample : Fin 10 → Ω → ℝ) (lam ε δ δ₁ : ℝ),
      Measurable p ∧ Measurable X ∧ MeasurableSet {ω | Y ω = 1} ∧
      (∀ᵐ ω ∂μ, Y ω = 0 ∨ Y ω = 1) ∧
      (μ[Y | MeasurableSpace.comap X inferInstance] =ᵐ[μ] fun ω ↦ p_star (X ω)) ∧
      (∀ k, Measurable fun ω ↦ (X_sample k ω, Y_sample k ω)) ∧
      iIndepFun (fun k ω ↦ (X_sample k ω, Y_sample k ω)) μ ∧
      (∀ k, IdentDistrib (fun ω ↦ (X_sample k ω, Y_sample k ω)) (fun ω ↦ (X ω, Y ω)) μ μ) ∧
      0 < lam ∧ IsLambdaRegular μ (fun ω ↦ p (X ω)) lam ∧
      0 < ε ∧ 0 < δ ∧ 0 < δ₁ ∧
      ∫ ω, |p_star (X ω) - p (X ω)| ∂μ ≤ ε ∧
      (1 / Real.sqrt 2) * lam⁻¹ * Real.log (3 * (10 : ℝ) / δ) ≤ (10 : ℝ) ∧
      μ.real {ω | 1 - δ₁ ≤ μ.real {ω' | ∃ ab ∈
        calibrationPopulation (consistencyGridSize lam ε δ δ₁ 10) δ p
          (fun k ↦ X_sample k ω) (fun k ↦ Y_sample k ω),
          ab.2 - ab.1 ≤ widthBoundSharp lam ε δ δ₁ 10 ∧ p (X ω') ∈ Set.Icc ab.1 ab.2}} < 1 - δ := by
  have : IsProbabilityMeasure unifUnitMeasure := unifUnitMeasure_isProbability
  let Ω := Fin 11 → ℝ
  let μ : Measure Ω := Measure.pi fun _ ↦ unifUnitMeasure
  have : IsProbabilityMeasure μ := Measure.pi.instIsProbabilityMeasure _
  let p : ℝ → ℝ := id
  let p_star : ℝ → ℝ := fun _ ↦ 0
  let X : Ω → ℝ := fun ω ↦ ω (Fin.last 10)
  let Y : Ω → ℝ := fun _ ↦ 0
  let X_sample : Fin 10 → Ω → ℝ := fun k ω ↦ ω k.castSucc
  let Y_sample : Fin 10 → Ω → ℝ := fun _ _ ↦ 0
  have hX_meas : Measurable X := measurable_pi_apply _
  have hY_meas : MeasurableSet {ω : Ω | Y ω = 1} := by simp [Y]
  have hY_bin : ∀ᵐ ω ∂μ, Y ω = 0 ∨ Y ω = 1 := Filter.Eventually.of_forall fun _ ↦ Or.inl rfl
  have h_tower : μ[Y | MeasurableSpace.comap X inferInstance] =ᵐ[μ] fun ω ↦ p_star (X ω) := by
    have hY0 : Y = (0 : Ω → ℝ) := rfl
    rw [hY0, condExp_zero]
    exact Filter.EventuallyEq.rfl
  have h_sample_meas : ∀ k : Fin 10, Measurable fun ω ↦ (X_sample k ω, Y_sample k ω) :=
    fun k ↦ (measurable_pi_apply _).prodMk measurable_const
  have h_indep : iIndepFun (fun k ω ↦ (X_sample k ω, Y_sample k ω)) μ := by
    have h_eval : iIndepFun (fun i (ω : Ω) ↦ ω i) μ :=
      ProbabilityTheory.iIndepFun_pi (fun _ ↦ measurable_id.aemeasurable)
    have h_pre : iIndepFun (fun (k : Fin 10) (ω : Ω) ↦ ω k.castSucc) μ :=
      h_eval.precomp (Fin.castSucc_injective 10)
    exact h_pre.comp (fun _ x ↦ (x, (0 : ℝ))) (fun _ ↦ measurable_id.prodMk measurable_const)
  have h_ident : ∀ k : Fin 10,
      IdentDistrib (fun ω ↦ (X_sample k ω, Y_sample k ω)) (fun ω ↦ (X ω, Y ω)) μ μ := by
    intro k
    have h_eval : ∀ j : Fin 11, IdentDistrib (fun ω : Ω ↦ ω j) id μ unifUnitMeasure := by
      intro j
      refine ⟨(measurable_pi_apply j).aemeasurable, measurable_id.aemeasurable, ?_⟩
      simpa using (MeasureTheory.measurePreserving_eval (fun _ : Fin 11 ↦ unifUnitMeasure)
        j).map_eq
    have h_same : IdentDistrib (fun ω : Ω ↦ ω k.castSucc) X μ μ :=
      (h_eval k.castSucc).trans (h_eval (Fin.last 10)).symm
    exact h_same.comp (measurable_id.prodMk measurable_const)
  have h_mp_X : MeasurePreserving X μ unifUnitMeasure :=
    MeasureTheory.measurePreserving_eval (fun _ : Fin 11 ↦ unifUnitMeasure) (Fin.last 10)
  have h_reg : IsLambdaRegular μ (fun ω ↦ p (X ω)) 1 := by
    refine ⟨h_mp_X.quasiMeasurePreserving.ae (ae_restrict_mem measurableSet_Icc), ?_⟩
    intro A hA hA_sub
    have h_mr : μ.real ((fun ω ↦ p (X ω)) ⁻¹' A) = unifUnitMeasure.real A :=
      congrArg ENNReal.toReal (h_mp_X.measure_preimage hA.nullMeasurableSet)
    rw [one_mul, h_mr, unifUnitMeasure, measureReal_restrict_apply hA,
      inter_eq_self_of_subset_left hA_sub]
  have h_err : ∫ ω, |p_star (X ω) - p (X ω)| ∂μ ≤ (1 : ℝ) := by
    have h_eq : (fun ω ↦ |p_star (X ω) - p (X ω)|) = fun ω ↦ (fun x : ℝ ↦ |x|) (X ω) := by
      ext ω; simp [p_star, p]
    rw [h_eq, ← integral_map_of_stronglyMeasurable hX_meas
      continuous_abs.measurable.stronglyMeasurable, h_mp_X.map_eq]
    have h_ae : ∀ᵐ x ∂unifUnitMeasure, x ∈ Set.Icc (0 : ℝ) 1 := ae_restrict_mem measurableSet_Icc
    have h_int : Integrable (fun x : ℝ ↦ |x|) unifUnitMeasure :=
      (Integrable.of_mem_Icc 0 1 measurable_id.aemeasurable h_ae).norm
    calc ∫ x, |x| ∂unifUnitMeasure
      _ ≤ ∫ _x, (1 : ℝ) ∂unifUnitMeasure := by
        refine integral_mono_ae h_int (integrable_const (1 : ℝ)) ?_
        filter_upwards [h_ae] with x hx
        rw [abs_of_nonneg hx.1]; exact hx.2
      _ = 1 := by rw [integral_const, probReal_univ, one_smul]
  have h_empty_cal : ∀ ω : Ω,
      calibrationPopulation (consistencyGridSize 1 1 (1 / 2) (1 / 2) 10) (1 / 2) p
        (fun k ↦ X_sample k ω) (fun k ↦ Y_sample k ω) = ∅ := by
    intro ω
    have hY_eq : (fun k : Fin 10 ↦ Y_sample k ω) = fun _ ↦ 0 := rfl
    rw [hY_eq]
    exact unrelaxed_calibrationPopulation_empty_of_zero_outcome (le_max_left 1 _)
      (by norm_num) (by norm_num) p (fun k ↦ X_sample k ω)
  have h_outer_empty :
      {ω : Ω | 1 - (1 / 2 : ℝ) ≤ μ.real {ω' | ∃ ab ∈
        calibrationPopulation (consistencyGridSize 1 1 (1 / 2) (1 / 2) 10) (1 / 2) p
          (fun k ↦ X_sample k ω) (fun k ↦ Y_sample k ω),
          ab.2 - ab.1 ≤ widthBoundSharp 1 1 (1 / 2) (1 / 2) 10 ∧
          p (X ω') ∈ Set.Icc ab.1 ab.2}} = ∅ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
    have h_inner : {ω' : Ω | ∃ ab ∈
        calibrationPopulation (consistencyGridSize 1 1 (1 / 2) (1 / 2) 10) (1 / 2) p
          (fun k ↦ X_sample k ω) (fun k ↦ Y_sample k ω),
          ab.2 - ab.1 ≤ widthBoundSharp 1 1 (1 / 2) (1 / 2) 10 ∧
          p (X ω') ∈ Set.Icc ab.1 ab.2} = ∅ := by
      rw [h_empty_cal ω]
      ext ω'; simp
    rw [h_inner, measureReal_empty]
    norm_num
  refine ⟨Ω, inferInstance, μ, ‹_›, p, p_star, X, Y, X_sample, Y_sample, 1, 1, 1 / 2, 1 / 2,
    measurable_id, hX_meas, hY_meas, hY_bin, h_tower, h_sample_meas, h_indep, h_ident,
    by norm_num, h_reg, by norm_num, by norm_num, by norm_num, h_err,
    uniformBernoulli_ten_sample_bound, ?_⟩
  rw [h_outer_empty, measureReal_empty]
  norm_num

/-- Literal `log(1 / δ₁)` formula in `\label{eq:width_function}` vanishes at `δ₁ = 1`. -/
theorem eq_width_function_vanishes_at_delta_one (c₀ lam ε δ : ℝ) (n : ℕ) :
    c₀ * Real.log (1 / (1 : ℝ)) *
      ((Real.log ((n : ℝ) / δ) / (lam * (n : ℝ))) ^ (1 / 3 : ℝ) + ε / (1 : ℝ)) = 0 := by
  simp

/-- Counterexample against literal `\label{eq:width_function}` (`sections/4-consistency.tex`):
for EVERY candidate universal constant `c₀ : ℝ`, on the `Unif([0, 1]) × Ber(X)` model at
`n = 10, λ = 1, ε = 1 / 100, δ = 1 / 2`, choosing `δ₁ ∈ (0, 1)` sufficiently close to `1`
makes `c₀ * log(1 / δ₁) * ((log(n / δ) / (λ n))^(1/3) + ε / δ₁) < 1 / 10 ≤ 1 / K`, so no
candidate interval `[a, b] ∈ gridCandidates K` satisfies the literal bound while `1 - δ₁ > 0`
and `1 - δ = 1 / 2 > 0`. -/
theorem eq_width_function_false_of_const (c₀ : ℝ) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (p p_star : ℝ → ℝ) (X : Ω → ℝ) (Y : Ω → ℝ)
      (X_sample : Fin 10 → Ω → ℝ) (Y_sample : Fin 10 → Ω → ℝ) (lam ε δ δ₁ : ℝ),
      Measurable p ∧ Measurable X ∧ MeasurableSet {ω | Y ω = 1} ∧
      (∀ᵐ ω ∂μ, Y ω = 0 ∨ Y ω = 1) ∧
      (μ[Y | MeasurableSpace.comap X inferInstance] =ᵐ[μ] fun ω ↦ p_star (X ω)) ∧
      (∀ k, Measurable fun ω ↦ (X_sample k ω, Y_sample k ω)) ∧
      iIndepFun (fun k ω ↦ (X_sample k ω, Y_sample k ω)) μ ∧
      (∀ k, IdentDistrib (fun ω ↦ (X_sample k ω, Y_sample k ω)) (fun ω ↦ (X ω, Y ω)) μ μ) ∧
      0 < lam ∧ IsLambdaRegular μ (fun ω ↦ p (X ω)) lam ∧
      0 < ε ∧ 0 < δ ∧ δ ≤ 1 ∧ 0 < δ₁ ∧ δ₁ ≤ 1 ∧
      ∫ ω, |p_star (X ω) - p (X ω)| ∂μ ≤ ε ∧
      (1 / Real.sqrt 2) * lam⁻¹ * Real.log (3 * (10 : ℝ) / δ) ≤ (10 : ℝ) ∧
      let K := consistencyGridSize lam ε δ δ₁ 10
      let C_eq := c₀ * Real.log (1 / δ₁) *
        ((Real.log ((10 : ℝ) / δ) / (lam * (10 : ℝ))) ^ (1 / 3 : ℝ) + ε / δ₁)
      μ.real {ω | 1 - δ₁ ≤ μ.real {ω' | ∃ ab ∈
        calibrationPopulationBoundary K δ p (fun k ↦ X_sample k ω) (fun k ↦ Y_sample k ω),
          ab.2 - ab.1 ≤ C_eq ∧ p (X ω') ∈ Set.Icc ab.1 ab.2}} < 1 - δ := by
  have hw := uniformBernoulli_witness_hypotheses
  rcases hw with ⟨hμ_prob, hp, hX, hY_meas, hY_bin, h_tower, h_sm, h_ind, h_id, h_reg, h_err,
    h_samp⟩
  let M : ℝ := max |c₀| 1
  have hM_ge1 : 1 ≤ M := le_max_right _ _
  let δ₁ : ℝ := max (1 / 2 : ℝ) (Real.exp (-(1 / (40 * M))))
  have hδ₁_ge_half : 1 / 2 ≤ δ₁ := le_max_left _ _
  have hδ₁_pos : 0 < δ₁ := lt_of_lt_of_le (by norm_num) hδ₁_ge_half
  have hδ₁_lt1 : δ₁ < 1 := by
    refine max_lt (by norm_num) ?_
    rw [Real.exp_lt_one_iff]
    have h40M : 0 < 40 * M := by positivity
    linarith [div_pos one_pos h40M]
  have h_log_le : Real.log (1 / δ₁) ≤ 1 / (40 * M) := by
    have hexp_le : Real.exp (-(1 / (40 * M))) ≤ δ₁ := le_max_right _ _
    have h1 := Real.log_le_log (Real.exp_pos _) hexp_le
    rw [Real.log_exp] at h1
    rw [one_div, Real.log_inv]
    linarith
  have h_log_nn : 0 ≤ Real.log (1 / δ₁) := by
    refine Real.log_nonneg ((one_le_div hδ₁_pos).mpr hδ₁_lt1.le)
  have h_term_le : (Real.log ((10 : ℝ) / (1 / 2 : ℝ)) / ((1 : ℝ) * (10 : ℝ))) ^ (1 / 3 : ℝ) +
      (1 / 100 : ℝ) / δ₁ ≤ 2 := by
    have h20_lt : ((10 : ℝ) / (1 / 2 : ℝ)) < Real.exp 4 := by
      have h_e : (2.71 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have h_pow : (2.71 : ℝ) ^ 4 < (Real.exp 1) ^ 4 := by gcongr
      rw [← Real.exp_nat_mul] at h_pow
      norm_num at h_pow ⊢
      linarith
    have h_log20 : Real.log ((10 : ℝ) / (1 / 2 : ℝ)) < 4 := by
      have h := Real.log_lt_log (by norm_num) h20_lt
      rwa [Real.log_exp] at h
    have h_log20_nn : 0 ≤ Real.log ((10 : ℝ) / (1 / 2 : ℝ)) := Real.log_nonneg (by norm_num)
    have h_q_le1 : Real.log ((10 : ℝ) / (1 / 2 : ℝ)) / ((1 : ℝ) * (10 : ℝ)) ≤ 1 := by linarith
    have h_rpow_le1 :
        (Real.log ((10 : ℝ) / (1 / 2 : ℝ)) / ((1 : ℝ) * (10 : ℝ))) ^ (1 / 3 : ℝ) ≤ 1 := by
      have := Real.rpow_le_rpow (by positivity) h_q_le1 (by norm_num : (0 : ℝ) ≤ 1 / 3)
      simpa using this
    have h_eps_le1 : (1 / 100 : ℝ) / δ₁ ≤ 1 := by
      rw [div_le_one hδ₁_pos]
      linarith
    linarith
  have hC_lt : c₀ * Real.log (1 / δ₁) *
      ((Real.log ((10 : ℝ) / (1 / 2 : ℝ)) / ((1 : ℝ) * (10 : ℝ))) ^ (1 / 3 : ℝ) +
        (1 / 100 : ℝ) / δ₁) < 1 / 10 := by
    have h_abs_c₀ : c₀ ≤ M := (le_abs_self c₀).trans (le_max_left _ _)
    have h_term_nn : 0 ≤ (Real.log ((10 : ℝ) / (1 / 2 : ℝ)) / ((1 : ℝ) * (10 : ℝ))) ^ (1 / 3 : ℝ) +
        (1 / 100 : ℝ) / δ₁ := by
      have : 0 ≤ Real.log ((10 : ℝ) / (1 / 2 : ℝ)) := Real.log_nonneg (by norm_num)
      positivity
    calc c₀ * Real.log (1 / δ₁) *
          ((Real.log ((10 : ℝ) / (1 / 2 : ℝ)) / ((1 : ℝ) * (10 : ℝ))) ^ (1 / 3 : ℝ) +
            (1 / 100 : ℝ) / δ₁)
      _ ≤ M * (1 / (40 * M)) * 2 := by
        refine mul_le_mul (mul_le_mul h_abs_c₀ h_log_le h_log_nn (by positivity))
          h_term_le h_term_nn (by positivity)
      _ = 1 / 20 := by field_simp [(by positivity : (0 : ℝ) < M).ne']; norm_num
      _ < 1 / 10 := by norm_num
  have hK_le10 : consistencyGridSize 1 (1 / 100) (1 / 2) δ₁ 10 ≤ 10 :=
    consistencyGridSize_le_n (by omega) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hδ₁_pos
  have h_empty : ∀ ω : Fin 11 → ℝ × ℝ,
      {ω' : Fin 11 → ℝ × ℝ | ∃ ab ∈ calibrationPopulationBoundary
          (consistencyGridSize 1 (1 / 100) (1 / 2) δ₁ 10) (1 / 2) id
          (fun k ↦ (ω k.castSucc).1)
          (fun k ↦ if (ω k.castSucc).2 ≤ (ω k.castSucc).1 then 1 else 0),
          ab.2 - ab.1 ≤ c₀ * Real.log (1 / δ₁) *
            ((Real.log ((10 : ℝ) / (1 / 2 : ℝ)) / ((1 : ℝ) * (10 : ℝ))) ^ (1 / 3 : ℝ) +
              (1 / 100 : ℝ) / δ₁) ∧
          (ω' (Fin.last 10)).1 ∈ Set.Icc ab.1 ab.2} = ∅ := by
    intro ω
    ext ω'
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
    intro ab hab_cal hab_len _h_mem
    have hab_grid := (mem_calibrationPopulationBoundary_iff _ _ _ _ _ _).mp hab_cal |>.1
    rw [mem_gridCandidates_iff] at hab_grid
    rcases hab_grid with ⟨i, _hi, j, _hj, hij, rfl⟩
    set K := consistencyGridSize 1 (1 / 100) (1 / 2) δ₁ 10
    have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr (le_max_left 1 _)
    have hK_le_r : (K : ℝ) ≤ 10 := Nat.cast_le.mpr hK_le10
    have h1_le_diff : (1 : ℝ) ≤ (j : ℝ) - (i : ℝ) := by
      have hij_sub : ((j - i : ℕ) : ℝ) = (j : ℝ) - (i : ℝ) := Nat.cast_sub hij.le
      have h1 : (1 : ℝ) ≤ ((j - i : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ j - i)
      linarith
    have h_len_ge : 1 / 10 ≤ (j : ℝ) / (K : ℝ) - (i : ℝ) / (K : ℝ) := by
      calc (1 / 10 : ℝ) ≤ 1 / (K : ℝ) := one_div_le_one_div_of_le hK_pos hK_le_r
        _ ≤ ((j : ℝ) - (i : ℝ)) / (K : ℝ) := div_le_div_of_nonneg_right h1_le_diff hK_pos.le
        _ = (j : ℝ) / (K : ℝ) - (i : ℝ) / (K : ℝ) := by ring
    linarith
  have h_outer_empty :
      {ω : Fin 11 → ℝ × ℝ | 1 - δ₁ ≤ (Measure.pi fun _ : Fin 11 ↦ unifBerBaseMeasure).real
        {ω' | ∃ ab ∈ calibrationPopulationBoundary
            (consistencyGridSize 1 (1 / 100) (1 / 2) δ₁ 10) (1 / 2) id
            (fun k ↦ (ω k.castSucc).1)
            (fun k ↦ if (ω k.castSucc).2 ≤ (ω k.castSucc).1 then 1 else 0),
          ab.2 - ab.1 ≤ c₀ * Real.log (1 / δ₁) *
            ((Real.log ((10 : ℝ) / (1 / 2 : ℝ)) / ((1 : ℝ) * (10 : ℝ))) ^ (1 / 3 : ℝ) +
              (1 / 100 : ℝ) / δ₁) ∧
          (ω' (Fin.last 10)).1 ∈ Set.Icc ab.1 ab.2}} = ∅ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
    rw [h_empty ω, measureReal_empty]
    linarith
  refine ⟨Fin 11 → ℝ × ℝ, inferInstance, Measure.pi fun _ ↦ unifBerBaseMeasure, hμ_prob,
    id, id, _, _, _, _, 1, 1 / 100, 1 / 2, δ₁,
    hp, hX, hY_meas, hY_bin, h_tower, h_sm, h_ind, h_id, by norm_num, h_reg,
    by norm_num, by norm_num, by norm_num, hδ₁_pos, hδ₁_lt1.le, h_err, h_samp, ?_⟩
  dsimp only
  simp only [id_eq]
  rw [h_outer_empty, measureReal_empty]
  norm_num

end ConsistencyErrata

end Papers.arxiv_2609_25388
