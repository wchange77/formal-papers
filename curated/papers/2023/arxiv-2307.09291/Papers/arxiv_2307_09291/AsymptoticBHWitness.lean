module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ying Jin, Emmanuel J. Candès, "Model-free
   selective inference under covariate shift via weighted conformal p-values", arXiv:2307.09291
   (v1), https://arxiv.org/abs/2307.09291. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_09291.AsymptoticBH

/-!
# Joint Covariate-Shifted Model Witness for Asymptotic BH FDR and Power

Explicit covariate-shifted `Bool × ℝ` probability model verifying joint satisfiability of the
hypotheses of Appendix A.4 Theorem A.3(ii-b) and its
deterministic `weightedConformalPVal` specializations (`sec3_method.tex:11-15`) of Jin and Candès
(`arXiv:2307.09291v1`) under standard Lean axioms.

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set Statistics
open scoped ENNReal Finset Topology

namespace Papers.arxiv_2307_09291

/-! ### Internal helpers -/
section InternalHelpers

private lemma prod_unitInterval_real_fst {α : Type*} [MeasurableSpace α] (ν : Measure α)
    {S : Set α} (hS : MeasurableSet S) :
    (ν.prod unitIntervalMeasure).real (Prod.fst ⁻¹' S) = ν.real S := by
  rw [← map_measureReal_apply measurable_fst hS, Measure.map_fst_prod, measure_univ, one_smul]

private lemma cdf_unitIntervalMeasure (s : ℝ) : cdf unitIntervalMeasure s = max 0 (min s 1) := by
  rw [cdf_eq_real, Measure.real, unitIntervalMeasure_def, Measure.restrict_apply measurableSet_Iic]
  rcases le_total s 0 with hs0 | hs0
  · rw [measure_mono_null (s := Iic s ∩ Icc 0 1) (t := {0}) (fun _ h ↦ mem_singleton_iff.mpr
      (le_antisymm (h.1.trans hs0) h.2.1)) (measure_singleton 0)]; simp [hs0.trans zero_le_one, hs0]
  · rcases le_total s 1 with hs1 | hs1
    · rw [show Iic s ∩ Icc (0 : ℝ) 1 = Icc 0 s from ext fun y ↦ ⟨fun h ↦ ⟨h.2.1, h.1⟩,
        fun h ↦ ⟨h.2, h.1, h.2.trans hs1⟩⟩, Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal hs0]
      simp [hs1, hs0]
    · rw [show Iic s ∩ Icc (0 : ℝ) 1 = Icc 0 1 from ext fun y ↦ ⟨fun h ↦ h.2,
        fun h ↦ ⟨h.2.trans hs1, h⟩⟩, Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal zero_le_one]
      simp [hs1]

private lemma asympPValCDF_eq_of_nullSingleton {𝒳 𝒴 : Type*} [MeasurableSpace 𝒳]
    [MeasurableSpace 𝒴] (Q : Measure (𝒳 × 𝒴)) [IsProbabilityMeasure Q]
    (Q_XYC : Measure ((𝒳 × 𝒴) × 𝒴)) {V : 𝒳 → 𝒴 → ℝ}
    (hV : Measurable (Function.uncurry V)) [NullSingletonClass (Q.map (Function.uncurry V))]
    (t : ℝ) : asympPValCDF Q Q_XYC V t =
      Q_XYC.real {p | cdf (Q.map (Function.uncurry V)) (V p.1.1 p.2) ≤ t} := by
  have hms : MeasurableSet {p : (𝒳 × 𝒴) × 𝒴 | cdf (Q.map (Function.uncurry V)) (V p.1.1 p.2) ≤ t} :=
    measurableSet_le ((monotone_cdf _).measurable.comp (hV.comp ((measurable_fst.comp
      measurable_fst).prodMk measurable_snd))) measurable_const
  rw [asympPValCDF_def, show {p : ((𝒳 × 𝒴) × 𝒴) × ℝ | limitWeightedPValCDF Q V (V p.1.1.1 p.1.2)
      p.2 ≤ t} = Prod.fst ⁻¹' {p | cdf (Q.map (Function.uncurry V)) (V p.1.1 p.2) ≤ t} from by
    ext ⟨p, u⟩; simp [limitWeightedPValCDF_eq_cdf_of_nullSingleton Q V hV],
    prod_unitInterval_real_fst Q_XYC hms]

end InternalHelpers

/-! ### Joint Covariate-Shifted Witness (`fdr_asymp_witness`) -/
section Witness

/-- Concrete `[Nontrivial]` covariate-shifted `Bool × ℝ` probability model verifying joint
satisfiability of `IsCovariateShift`, `hex`, `hleft`, `NullSingletonClass`, `t^* = 3 / 4`,
asymptotic FDR `1 / 4 ≤ 3 / 4`, and asymptotic power `1`. -/
theorem fdr_asymp_witness :
    let P_X : Measure Bool := (1 / 2 : ℝ≥0∞) • Measure.dirac true +
      (1 / 2 : ℝ≥0∞) • Measure.dirac false
    let P : Measure (Bool × ℝ) := P_X.prod unitIntervalMeasure
    let w : Bool → ℝ := fun b ↦ if b then 3 / 2 else 1 / 2
    let Q : Measure (Bool × ℝ) := P.withDensity fun z ↦ ENNReal.ofReal (w z.1)
    let C_law : Measure ℝ := (2 : ℝ≥0∞) • volume.restrict (Set.Icc (0 : ℝ) (1 / 2))
    let Q_XYC : Measure ((Bool × ℝ) × ℝ) := Q.prod C_law
    let V : Bool → ℝ → ℝ := fun _ y ↦ y
    let Ω := (ℕ → Bool × ℝ) × (ℕ → ((Bool × ℝ) × ℝ) × ℝ)
    let μ : Measure Ω := (Measure.infinitePi fun _ : ℕ ↦ P).prod
      (Measure.infinitePi fun _ : ℕ ↦ Q_XYC.prod unitIntervalMeasure)
    let Z_cal : ℕ → Ω → Bool × ℝ := fun i ω ↦ ω.1 i
    let Z_testC : ℕ → Ω → (Bool × ℝ) × ℝ := fun j ω ↦ (ω.2 j).1
    let U : ℕ → Ω → ℝ := fun j ω ↦ (ω.2 j).2
    IsCovariateShift P Q w ∧ P ≠ Q ∧ (∀ b, w b ≤ 3 / 2) ∧ Q_XYC.map Prod.fst = Q ∧
      IsMonotoneScore V ∧ Measurable (Function.uncurry V) ∧
      NullSingletonClass (Q.map (Function.uncurry V)) ∧ asympBHThreshold Q Q_XYC V (3 / 4) = 3 / 4 ∧
      (∃ t' ∈ Set.Ioc (0 : ℝ) 1, asympBHRatio Q Q_XYC V t' < ENNReal.ofReal (3 / 4)) ∧
      (∀ ε > 0, ∃ t ∈ Set.Ioo (asympBHThreshold Q Q_XYC V (3 / 4) - ε)
        (asympBHThreshold Q Q_XYC V (3 / 4)), asympBHRatio Q Q_XYC V t < ENNReal.ofReal (3 / 4)) ∧
      (∀ m : ℕ, ∀ ε > 0, ∀ᶠ n : ℕ in atTop, selectiveFDR μ (fun ω ↦ bhRejectionSet (3 / 4)
          fun j : Fin m ↦ randWeightedConformalPVal w V (fun i : Fin (n + 1) ↦ Z_cal i ω)
            (Z_testC j ω).1.1 (Z_testC j ω).2 (U j ω))
        (fun ω ↦ @Finset.filter (Fin m) (fun j ↦ (Z_testC j ω).1.2 ≤ (Z_testC j ω).2)
          (Classical.decPred _) Finset.univ) ≤ 3 / 4 + ε) ∧
      Tendsto (fun mn : ℕ × ℕ ↦ selectiveFDR μ (fun ω ↦ bhRejectionSet (3 / 4)
          fun j : Fin (mn.1 + 1) ↦ randWeightedConformalPVal w V
            (fun i : Fin (mn.2 + 1) ↦ Z_cal i ω) (Z_testC j ω).1.1 (Z_testC j ω).2 (U j ω))
        (fun ω ↦ @Finset.filter (Fin (mn.1 + 1)) (fun j ↦ (Z_testC j ω).1.2 ≤ (Z_testC j ω).2)
          (Classical.decPred _) Finset.univ)) (atTop ×ˢ atTop) (𝓝 (1 / 4)) ∧
      Tendsto (fun mn : ℕ × ℕ ↦ selectivePower μ (fun ω ↦ bhRejectionSet (3 / 4)
          fun j : Fin (mn.1 + 1) ↦ randWeightedConformalPVal w V
            (fun i : Fin (mn.2 + 1) ↦ Z_cal i ω) (Z_testC j ω).1.1 (Z_testC j ω).2 (U j ω))
        (fun ω ↦ @Finset.filter (Fin (mn.1 + 1)) (fun j ↦ ¬ (Z_testC j ω).1.2 ≤ (Z_testC j ω).2)
          (Classical.decPred _) Finset.univ)) (atTop ×ˢ atTop) (𝓝 1) ∧
      Tendsto (fun mn : ℕ × ℕ ↦ selectiveFDR μ (fun ω ↦ bhRejectionSet (3 / 4)
          fun j : Fin (mn.1 + 1) ↦ weightedConformalPVal w V
            (fun i : Fin (mn.2 + 1) ↦ Z_cal i ω) (Z_testC j ω).1.1 (Z_testC j ω).2)
        (fun ω ↦ @Finset.filter (Fin (mn.1 + 1)) (fun j ↦ (Z_testC j ω).1.2 ≤ (Z_testC j ω).2)
          (Classical.decPred _) Finset.univ)) (atTop ×ˢ atTop) (𝓝 (1 / 4)) ∧
      Tendsto (fun mn : ℕ × ℕ ↦ selectivePower μ (fun ω ↦ bhRejectionSet (3 / 4)
          fun j : Fin (mn.1 + 1) ↦ weightedConformalPVal w V
            (fun i : Fin (mn.2 + 1) ↦ Z_cal i ω) (Z_testC j ω).1.1 (Z_testC j ω).2)
        (fun ω ↦ @Finset.filter (Fin (mn.1 + 1)) (fun j ↦ ¬ (Z_testC j ω).1.2 ≤ (Z_testC j ω).2)
          (Classical.decPred _) Finset.univ)) (atTop ×ˢ atTop) (𝓝 1) := by
  intro P_X P w Q C_law Q_XYC V Ω μ Z_cal Z_testC U
  have hPX_prob : IsProbabilityMeasure P_X := ⟨by
    simp only [P_X, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      measure_univ, mul_one]; exact ENNReal.add_halves 1⟩
  have hw_m : Measurable w := .of_discrete
  have hw_pos : ∀ b, 0 < w b := fun b ↦ by cases b <;> norm_num [w]
  have hw_le : ∀ b, w b ≤ 3 / 2 := fun b ↦ by cases b <;> norm_num [w]
  have h12 : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
  have h_w_int : ∫⁻ b, ENNReal.ofReal (w b) ∂P_X = 1 := by
    simp only [P_X, lintegral_add_measure, lintegral_smul_measure, lintegral_dirac, smul_eq_mul, w,
      ite_true, Bool.false_eq_true, ite_false]
    rw [h12, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
  have hQ_prob : IsProbabilityMeasure Q := ⟨by
    rw [show Q = P.withDensity fun z ↦ ENNReal.ofReal (w z.1) from rfl, withDensity_apply _ .univ,
      Measure.restrict_univ, show (fun z : Bool × ℝ ↦ ENNReal.ofReal (w z.1)) =
        fun z ↦ ENNReal.ofReal (w z.1) * (1 : ℝ≥0∞) from by simp,
      show P = P_X.prod unitIntervalMeasure from rfl,
      lintegral_prod_mul hw_m.ennreal_ofReal.aemeasurable measurable_const.aemeasurable]
    simp [h_w_int]⟩
  have h_cov : IsCovariateShift P Q w := ⟨inferInstance, hQ_prob, hw_m, hw_pos, rfl⟩
  have hP_ne_Q : P ≠ Q := fun h_eq ↦ by
    have h1 := congrArg (fun ν : Measure (Bool × ℝ) ↦ (ν ({true} ×ˢ univ)).toReal) h_eq
    have hp : (P ({true} ×ˢ univ)).toReal = 1 / 2 := by simp [P, P_X, Measure.prod_prod]
    have hq_v : (Q ({true} ×ˢ univ)).toReal = 3 / 4 := by
      rw [show Q = P.withDensity fun z ↦ ENNReal.ofReal (w z.1) from rfl, withDensity_apply _
          ((measurableSet_singleton true).prod .univ), ← lintegral_indicator
          ((measurableSet_singleton true).prod .univ), show (({true} : Set Bool) ×ˢ
          (univ : Set ℝ)).indicator (fun z ↦ ENNReal.ofReal (w z.1)) = fun z : Bool × ℝ ↦
          ({true} : Set Bool).indicator (fun b ↦ ENNReal.ofReal (w b)) z.1 * (1 : ℝ≥0∞) from by
          ext ⟨b, y⟩; cases b <;> simp, show P = P_X.prod unitIntervalMeasure from rfl,
        lintegral_prod_mul (f := fun b ↦ ({true} : Set Bool).indicator
          (fun b ↦ ENNReal.ofReal (w b)) b) (g := fun _ : ℝ ↦ (1 : ℝ≥0∞))
          (hw_m.ennreal_ofReal.indicator (measurableSet_singleton true)).aemeasurable
          measurable_const.aemeasurable]
      simp [P_X, w, ENNReal.toReal_mul]; norm_num
    linarith
  have hC_prob : IsProbabilityMeasure C_law := ⟨by
    simp only [C_law, smul_apply, smul_eq_mul, Measure.restrict_apply_univ, Real.volume_Icc,
      sub_zero]
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 from by simp, ← ENNReal.ofReal_mul (by norm_num)]
    norm_num⟩
  have hQ_fst : Q_XYC.map Prod.fst = Q := by simp [Q_XYC, Measure.map_fst_prod]
  have hV_mono : IsMonotoneScore V := fun _ _ _ hle ↦ hle
  have hV_m : Measurable (Function.uncurry V) := measurable_snd
  have hQ_V_map : Q.map (Function.uncurry V) = unitIntervalMeasure := by
    ext s hs; rw [Measure.map_apply hV_m hs, show Q = P.withDensity fun z ↦ ENNReal.ofReal (w z.1)
      from rfl, withDensity_apply _ (hV_m hs), ← lintegral_indicator (hV_m hs),
      show (Function.uncurry V ⁻¹' s).indicator (fun z : Bool × ℝ ↦ ENNReal.ofReal (w z.1)) =
        fun z ↦ ENNReal.ofReal (w z.1) * s.indicator 1 z.2 from by
          ext ⟨b, y⟩; by_cases hy : y ∈ s <;> simp [V, hy],
      show P = P_X.prod unitIntervalMeasure from rfl, lintegral_prod_mul (f := fun b ↦
        ENNReal.ofReal (w b)) (g := s.indicator (1 : ℝ → ℝ≥0∞)) hw_m.ennreal_ofReal.aemeasurable
        (measurable_const.indicator hs).aemeasurable, h_w_int, one_mul, lintegral_indicator_one hs]
  have hnull_V : NullSingletonClass (Q.map (Function.uncurry V)) := ⟨fun x ↦ by
    rw [hQ_V_map, unitIntervalMeasure_def, Measure.restrict_apply' measurableSet_Icc]
    exact measure_mono_null inter_subset_left (measure_singleton x)⟩
  have hC_mem : ∀ᵐ c ∂C_law, c ∈ Set.Icc (0 : ℝ) (1 / 2) := by
    rw [ae_iff, show C_law = (2 : ℝ≥0∞) • volume.restrict (Set.Icc (0 : ℝ) (1 / 2)) from rfl,
      smul_apply, smul_eq_mul, ae_iff.mp (ae_restrict_mem measurableSet_Icc), mul_zero]
  have hC_real (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : C_law.real (Iic t) = min (2 * t) 1 := by
    rw [Measure.real, show C_law = (2 : ℝ≥0∞) • volume.restrict (Set.Icc (0 : ℝ) (1 / 2)) from rfl,
      smul_apply, smul_eq_mul, Measure.restrict_apply measurableSet_Iic, ENNReal.toReal_mul]
    rcases le_total t (1 / 2) with ht12 | ht12
    · rw [show Iic t ∩ Icc (0 : ℝ) (1 / 2) = Icc 0 t from ext fun c ↦
        ⟨fun h ↦ ⟨h.2.1, h.1⟩, fun h ↦ ⟨h.2, h.1, h.2.trans ht12⟩⟩, Real.volume_Icc, sub_zero,
        ENNReal.toReal_ofReal ht.1]
      simp [ENNReal.toReal_ofNat, min_eq_left (by linarith : 2 * t ≤ 1)]
    · rw [show Iic t ∩ Icc (0 : ℝ) (1 / 2) = Icc 0 (1 / 2) from ext fun c ↦
        ⟨fun h ↦ h.2, fun h ↦ ⟨h.2.trans ht12, h⟩⟩, Real.volume_Icc, sub_zero,
        ENNReal.toReal_ofReal (by norm_num)]
      simp [ENNReal.toReal_ofNat, min_eq_right (by linarith : 1 ≤ 2 * t)]
  have h_cdf (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : asympPValCDF Q Q_XYC V t = min (2 * t) 1 := by
    rw [asympPValCDF_eq_of_nullSingleton Q Q_XYC hV_m t, hQ_V_map]
    have h_ae : {p : (Bool × ℝ) × ℝ | cdf unitIntervalMeasure (V p.1.1 p.2) ≤ t} =ᵐ[Q_XYC]
        {p : (Bool × ℝ) × ℝ | p.2 ≤ t} := (Measure.quasiMeasurePreserving_snd.ae hC_mem).mono
      fun p hc ↦ by
        simp only [mem_ofPred_eq, V]
        rw [cdf_unitIntervalMeasure, min_eq_left (hc.2.trans (by norm_num)), max_eq_right hc.1]
    rw [measureReal_congr h_ae, show {p : (Bool × ℝ) × ℝ | p.2 ≤ t} = Prod.snd ⁻¹' Iic t from rfl,
      ← map_measureReal_apply measurable_snd measurableSet_Iic,
      show Q_XYC.map Prod.snd = C_law by simp [Q_XYC, Measure.map_snd_prod], hC_real t ht]
  have ht_star : asympBHThreshold Q Q_XYC V (3 / 4) = 3 / 4 := by
    rw [asympBHThreshold_eq_sSup_le_mul Q Q_XYC V (by norm_num)]
    exact le_antisymm (csSup_le ⟨0, ⟨⟨le_rfl, zero_le_one⟩, mul_nonneg (by norm_num)
      (asympPValCDF_nonneg _ _ _ _)⟩⟩ fun t ht ↦ by nlinarith [asympPValCDF_le_one Q Q_XYC V t,
      ht.2]) (le_csSup ⟨1, fun _ ht ↦ ht.1.2⟩ ⟨⟨by norm_num, by norm_num⟩, by
      rw [h_cdf (3 / 4) ⟨by norm_num, by norm_num⟩]; norm_num⟩)
  have hhex : ∃ t' ∈ Set.Ioc (0 : ℝ) 1, asympBHRatio Q Q_XYC V t' < ENNReal.ofReal (3 / 4) :=
    ⟨1 / 2, ⟨by norm_num, by norm_num⟩, (asympBHRatio_lt_iff Q Q_XYC V (by norm_num)
      (by norm_num)).mpr (by rw [h_cdf (1 / 2) ⟨by norm_num, by norm_num⟩]; norm_num)⟩
  have hhleft : ∀ ε > 0, ∃ t ∈ Set.Ioo (asympBHThreshold Q Q_XYC V (3 / 4) - ε)
      (asympBHThreshold Q Q_XYC V (3 / 4)), asympBHRatio Q Q_XYC V t < ENNReal.ofReal (3 / 4) := by
    intro ε hε; set t := max (1 / 2) (3 / 4 - min ε (1 / 4) / 2)
    have hε' := lt_min hε (by norm_num : (0 : ℝ) < 1 / 4)
    have ht_lt : t < 3 / 4 := max_lt (by norm_num) (by linarith)
    have ht_gt : 3 / 4 - ε < t := lt_max_of_lt_right (by linarith [min_le_left ε (1 / 4)])
    have ht12 : (1 / 2 : ℝ) ≤ t := le_max_left _ _
    refine ⟨t, ⟨by rw [ht_star]; exact ht_gt, by rw [ht_star]; exact ht_lt⟩,
      (asympBHRatio_lt_iff Q Q_XYC V (by norm_num) (by linarith)).mpr ?_⟩
    rw [h_cdf t ⟨by linarith, by linarith⟩, min_eq_right (by linarith)]; linarith
  have hm_le : MeasurableSet {p : (Bool × ℝ) × ℝ | p.1.2 ≤ p.2} :=
    (measurable_snd.comp measurable_fst).prodMk measurable_snd measurableSet_le'
  have hQ_null : Q_XYC.real {p | p.1.2 ≤ p.2} = 1 / 4 := by
    have hm : Q_XYC {p : (Bool × ℝ) × ℝ | p.1.2 ≤ p.2} = ENNReal.ofReal (1 / 4) := by
      rw [show Q_XYC = Q.prod C_law from rfl, Measure.prod_apply_symm hm_le]
      have hin (c : ℝ) : Q ((fun x : Bool × ℝ ↦ (x, c)) ⁻¹' {p : (Bool × ℝ) × ℝ | p.1.2 ≤ p.2}) =
          unitIntervalMeasure (Iic c) := by
        change Q (Function.uncurry V ⁻¹' Iic c) = unitIntervalMeasure (Iic c)
        rw [← Measure.map_apply hV_m measurableSet_Iic, hQ_V_map]
      simp_rw [hin, show C_law = (2 : ℝ≥0∞) • volume.restrict (Set.Icc (0 : ℝ) (1 / 2)) from rfl,
        lintegral_smul_measure]
      have hae_c : (fun c : ℝ ↦ unitIntervalMeasure (Iic c)) =ᵐ[volume.restrict (Set.Icc 0 (1 / 2))]
          fun c ↦ ENNReal.ofReal c := (ae_restrict_mem measurableSet_Icc).mono fun c hc ↦ by
        dsimp only; rw [unitIntervalMeasure_def, Measure.restrict_apply measurableSet_Iic,
          show Iic c ∩ Icc (0 : ℝ) 1 = Icc 0 c from ext fun y ↦ ⟨fun h ↦ ⟨h.2.1, h.1⟩,
            fun h ↦ ⟨h.2, h.1, h.2.trans (hc.2.trans (by norm_num))⟩⟩, Real.volume_Icc, sub_zero]
      rw [lintegral_congr_ae hae_c, ← ofReal_integral_eq_lintegral_ofReal (show IntegrableOn
          (fun x : ℝ ↦ x) (Set.Icc 0 (1 / 2)) volume from continuousOn_id.integrableOn_Icc)
          ((ae_restrict_mem measurableSet_Icc).mono fun _ h ↦ h.1), integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (by norm_num), integral_id, smul_eq_mul,
        ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num)]; norm_num
    rw [Measure.real, hm, ENNReal.toReal_ofReal (by norm_num)]
  have hQ_alt : Q_XYC.real {p | ¬ p.1.2 ≤ p.2} = 3 / 4 := by
    have hc := probReal_compl_eq_one_sub (μ := Q_XYC) hm_le
    change Q_XYC.real {p | ¬ p.1.2 ≤ p.2} = 1 - Q_XYC.real {p | p.1.2 ≤ p.2} at hc; linarith
  have hQ_num_eq (A : Set ((Bool × ℝ) × ℝ)) : Q_XYC.real {p | cdf (Q.map (Function.uncurry V))
      (V p.1.1 p.2) ≤ asympBHThreshold Q Q_XYC V (3 / 4) ∧ p ∈ A} = Q_XYC.real A :=
    measureReal_congr ((Measure.quasiMeasurePreserving_snd.ae hC_mem).mono fun p hc ↦ by
      simp only [mem_ofPred_eq]
      rw [hQ_V_map, ht_star, cdf_unitIntervalMeasure,
        min_eq_left (hc.2.trans (by norm_num)), max_eq_right hc.1]
      exact and_iff_right (show V p.1.1 p.2 ≤ 3 / 4 by dsimp [V]; linarith [hc.2]))
  have hQ_num_fdr : Q_XYC.real {p | cdf (Q.map (Function.uncurry V)) (V p.1.1 p.2) ≤
      asympBHThreshold Q Q_XYC V (3 / 4) ∧ p.1.2 ≤ p.2} = 1 / 4 :=
    (hQ_num_eq {p | p.1.2 ≤ p.2}).trans hQ_null
  have hQ_num_pwr : Q_XYC.real {p | cdf (Q.map (Function.uncurry V)) (V p.1.1 p.2) ≤
      asympBHThreshold Q Q_XYC V (3 / 4) ∧ ¬ p.1.2 ≤ p.2} = 3 / 4 :=
    (hQ_num_eq {p | ¬ p.1.2 ≤ p.2}).trans hQ_alt
  have h_cdf_34 : asympPValCDF Q Q_XYC V (asympBHThreshold Q Q_XYC V (3 / 4)) = 1 := by
    rw [ht_star, h_cdf (3 / 4) ⟨by norm_num, by norm_num⟩]; norm_num
  have h_rand_lim {A : Set ((Bool × ℝ) × ℝ)} (hA : MeasurableSet A) :
      (Q_XYC.prod unitIntervalMeasure).real {p | limitWeightedPValCDF Q V (V p.1.1.1 p.1.2) p.2 ≤
        asympBHThreshold Q Q_XYC V (3 / 4) ∧ p.1 ∈ A} = Q_XYC.real A := by
    have hm_sub : MeasurableSet {p : (Bool × ℝ) × ℝ | cdf (Q.map (Function.uncurry V)) (V p.1.1 p.2)
        ≤ asympBHThreshold Q Q_XYC V (3 / 4) ∧ p ∈ A} := (measurableSet_le
      ((monotone_cdf _).measurable.comp (hV_m.comp ((measurable_fst.comp measurable_fst).prodMk
        measurable_snd))) measurable_const).inter hA
    rw [show {p : ((Bool × ℝ) × ℝ) × ℝ | limitWeightedPValCDF Q V (V p.1.1.1 p.1.2) p.2 ≤
        asympBHThreshold Q Q_XYC V (3 / 4) ∧ p.1 ∈ A} = Prod.fst ⁻¹' {p |
        cdf (Q.map (Function.uncurry V)) (V p.1.1 p.2) ≤ asympBHThreshold Q Q_XYC V (3 / 4) ∧
        p ∈ A} from by ext ⟨p, u⟩; simp [limitWeightedPValCDF_eq_cdf_of_nullSingleton Q V hV_m],
      prod_unitInterval_real_fst Q_XYC hm_sub, hQ_num_eq A]
  have hZ_cal_m (i : ℕ) : Measurable (Z_cal i) := (measurable_pi_apply i).comp measurable_fst
  have hZ_testC_m (j : ℕ) : Measurable (Z_testC j) :=
    measurable_fst.comp ((measurable_pi_apply j).comp measurable_snd)
  have hU_m (j : ℕ) : Measurable (U j) :=
    measurable_snd.comp ((measurable_pi_apply j).comp measurable_snd)
  have hmap_cal (i : ℕ) : μ.map (Z_cal i) = P := by
    rw [show Z_cal i = (fun f : ℕ → Bool × ℝ ↦ f i) ∘ Prod.fst from rfl,
      ← Measure.map_map (measurable_pi_apply i) measurable_fst, Measure.map_fst_prod, measure_univ,
      one_smul, Measure.infinitePi_map_eval]
  have hmap_test (j : ℕ) :
      μ.map (fun ω ↦ (Z_testC j ω, U j ω)) = Q_XYC.prod unitIntervalMeasure := by
    rw [show (fun ω : Ω ↦ (Z_testC j ω, U j ω)) = (fun f : ℕ → ((Bool × ℝ) × ℝ) × ℝ ↦ f j) ∘
        Prod.snd from rfl, ← Measure.map_map (measurable_pi_apply j) measurable_snd,
      Measure.map_snd_prod, measure_univ, one_smul, Measure.infinitePi_map_eval]
  have hmap_test_det (j : ℕ) : μ.map (Z_testC j) = Q_XYC := by
    rw [show Z_testC j = Prod.fst ∘ fun ω ↦ (Z_testC j ω, U j ω) from rfl,
      ← Measure.map_map measurable_fst ((hZ_testC_m j).prodMk (hU_m j)), hmap_test j,
      Measure.map_fst_prod, measure_univ, one_smul]
  have hindep_cal_i : iIndepFun Z_cal μ := (iIndepFun_iff_map_fun_eq_infinitePi_map hZ_cal_m).mpr
    (by simp_rw [hmap_cal]; rw [show (fun ω : Ω ↦ fun i ↦ Z_cal i ω) = Prod.fst from rfl,
      Measure.map_fst_prod, measure_univ, one_smul])
  have hindep_test_i : iIndepFun (fun j ω ↦ (Z_testC j ω, U j ω)) μ :=
    (iIndepFun_iff_map_fun_eq_infinitePi_map fun j ↦ (hZ_testC_m j).prodMk (hU_m j)).mpr
      (by simp_rw [hmap_test]; rw [show (fun ω : Ω ↦ fun j ↦ (Z_testC j ω, U j ω)) = Prod.snd
        from rfl, Measure.map_snd_prod, measure_univ, one_smul])
  have hindep_cal_test : IndepFun (fun ω i ↦ Z_cal i ω) (fun ω j ↦ (Z_testC j ω, U j ω)) μ :=
    (indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
      measurable_snd.aemeasurable).mpr (by rw [show (fun ω : Ω ↦ (ω.1, ω.2)) = id from rfl,
      Measure.map_id, Measure.map_fst_prod, Measure.map_snd_prod, measure_univ, measure_univ,
      one_smul, one_smul])
  have hc : Pairwise fun i j ↦ IndepFun (Z_cal i) (Z_cal j) μ :=
    fun _ _ hne ↦ hindep_cal_i.indepFun hne
  have ht : Pairwise fun j l ↦
      IndepFun (fun ω ↦ (Z_testC j ω, U j ω)) (fun ω ↦ (Z_testC l ω, U l ω)) μ :=
    fun _ _ hne ↦ hindep_test_i.indepFun hne
  have htd : Pairwise fun j l ↦ IndepFun (Z_testC j) (Z_testC l) μ := fun _ _ hne ↦
    (hindep_test_i.comp (fun _ ↦ Prod.fst) (fun _ ↦ measurable_fst)).indepFun hne
  let hq34 : (3 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  exact ⟨h_cov, hP_ne_Q, hw_le, hQ_fst, hV_mono, hV_m, hnull_V, ht_star, hhex, hhleft,
    fun m ↦ eventually_bh_randWeightedConformalPVal_fdr_le h_cov (by norm_num) hw_le
      measurableSet_le' hV_mono hV_m hQ_fst hZ_cal_m hmap_cal hc hZ_testC_m hU_m hmap_test
      hindep_test_i hindep_cal_test hq34,
    by have h0 := tendsto_joint_bh_fdr h_cov (by norm_num) hw_le measurableSet_le' hV_m hZ_cal_m
         hmap_cal hc hZ_testC_m hU_m hmap_test ht hq34 hhex hhleft
       rwa [show (Q_XYC.prod unitIntervalMeasure).real {p | limitWeightedPValCDF Q V (V p.1.1.1
         p.1.2) p.2 ≤ asympBHThreshold Q Q_XYC V (3 / 4) ∧ p.1.1.2 ≤ p.1.2} = 1 / 4 from
         (h_rand_lim hm_le).trans hQ_null, h_cdf_34, div_one] at h0,
    by have h0 := tendsto_joint_bh_power h_cov (by norm_num) hw_le measurableSet_le' hV_m hZ_cal_m
         hmap_cal hc hZ_testC_m hU_m hmap_test ht hq34 hhex hhleft (by linarith)
       rwa [show (Q_XYC.prod unitIntervalMeasure).real {p | limitWeightedPValCDF Q V (V p.1.1.1
         p.1.2) p.2 ≤ asympBHThreshold Q Q_XYC V (3 / 4) ∧ ¬ p.1.1.2 ≤ p.1.2} = 3 / 4 from
         (h_rand_lim hm_le.compl).trans hQ_alt, hQ_alt, div_self (by norm_num)] at h0,
    by have h0 := tendsto_joint_bh_weightedConformalPVal_fdr h_cov (by norm_num) hw_le hV_m hZ_cal_m
         hmap_cal hc hZ_testC_m hmap_test_det hq34 htd hhex hhleft measurableSet_le'
       rwa [hQ_num_fdr, h_cdf_34, div_one] at h0,
    by have h0 := tendsto_joint_bh_weightedConformalPVal_power h_cov (by norm_num) hw_le hV_m
         hZ_cal_m hmap_cal hc hZ_testC_m hmap_test_det hq34 htd hhex hhleft measurableSet_le'
         (by linarith)
       rwa [hQ_num_pwr, hQ_alt, div_self (by norm_num)] at h0⟩

end Witness
end Papers.arxiv_2307_09291
