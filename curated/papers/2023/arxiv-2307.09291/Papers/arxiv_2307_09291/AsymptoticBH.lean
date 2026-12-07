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

public import Mathlib.Probability.ConditionalProbability
public import Papers.arxiv_2307_09291.AsymptoticBHThreshold

import Mathlib.Probability.StrongLaw

/-!
# Exact Asymptotic BH FDR and Power and Deterministic P-Values

Formalization of Appendix A.4 Theorem A.3(ii-b) (`\label{thm:fdr_asymp_full}`,
`appendix.tex:123-132, 845-872`) and deterministic `weightedConformalPVal` specializations
(`sec3_method.tex:11-15`) of Jin and Candès (`arXiv:2307.09291v1`) under standard Lean axioms.

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set Statistics
open scoped ENNReal Finset Topology

namespace Papers.arxiv_2307_09291

/-! ### Internal helpers -/
section InternalHelpers
private lemma integrable_of_nonneg_le_one {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {f : α → ℝ} (hf : Measurable f) (hb : ∀ x, 0 ≤ f x ∧ f x ≤ 1) :
    Integrable f μ := Integrable.mono' (integrable_const 1) hf.aestronglyMeasurable
    (ae_of_all μ fun x ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (hb x).1]; exact (hb x).2)
private lemma sum_ite_bh_eq_card {m : ℕ} (R H : Finset (Fin m)) :
    (∑ j : Fin m, if j ∈ R ∧ j ∈ H then (1 : ℝ) else 0) = (#(R ∩ H) : ℝ) := by
  classical
  rw [Finset.sum_boole]; congr 2; ext j; simp
private lemma measurable_bh_num {α : Type*} [MeasurableSpace α] {m : ℕ} (q : ℝ)
    {p : α → Fin m → ℝ} (hp : ∀ j : Fin m, Measurable fun x ↦ p x j)
    {P : Fin m → α → Prop} (hP : ∀ j : Fin m, MeasurableSet {x : α | P j x}) :
    Measurable fun x : α ↦ ∑ j : Fin m, if j ∈ bhRejectionSet q (p x) ∧
      j ∈ @Finset.filter (Fin m) (fun j ↦ P j x) (Classical.decPred _) Finset.univ
      then (1 : ℝ) else 0 := by
  classical
  have hc := measurable_stepUpCount (bhThreshold (Fin m) q) hp
  refine Finset.measurable_fun_sum Finset.univ fun j _ ↦ ?_
  simp_rw [bhRejectionSet_def, mem_stepUpSet_iff, Finset.mem_filter, Finset.mem_univ, true_and]
  exact Measurable.ite (((measurableSet_lt measurable_const hc).inter (measurableSet_le (hp j)
    ((Measurable.of_discrete (f := bhThreshold (Fin m) q)).comp hc))).inter (hP j))
    measurable_const measurable_const
private lemma measurable_selectiveFDP_bh {α : Type*} [MeasurableSpace α] {m : ℕ} {q : ℝ}
    (hq : 0 ≤ q) {p : α → Fin m → ℝ} (hp : ∀ j : Fin m, Measurable fun x ↦ p x j)
    {P : Fin m → α → Prop} (hP : ∀ j : Fin m, MeasurableSet {x : α | P j x}) :
    Measurable fun x : α ↦ selectiveFDP (bhRejectionSet q (p x))
      (@Finset.filter (Fin m) (fun j ↦ P j x) (Classical.decPred _) Finset.univ) := by
  have hd : Measurable fun x : α ↦ max (#(bhRejectionSet q (p x)) : ℝ) 1 := by
    simp_rw [fun x ↦ (card_bhRejectionSet hq (p x)).trans (bhCount_def _ _)]
    exact (Measurable.of_discrete (f := fun k : ℕ ↦ max (k : ℝ) 1)).comp
      (measurable_stepUpCount (bhThreshold (Fin m) q) hp)
  simp_rw [selectiveFDP_def, ← sum_ite_bh_eq_card]; exact (measurable_bh_num q hp hP).div hd
private lemma measurable_selectivePower_bh {α : Type*} [MeasurableSpace α] {m : ℕ} (q : ℝ)
    {p : α → Fin m → ℝ} (hp : ∀ j : Fin m, Measurable fun x ↦ p x j)
    {P : Fin m → α → Prop} (hP : ∀ j : Fin m, MeasurableSet {x : α | P j x}) :
    Measurable fun x : α ↦ (#(bhRejectionSet q (p x) ∩ @Finset.filter (Fin m) (fun j ↦ P j x)
        (Classical.decPred _) Finset.univ) : ℝ) / max (#(@Finset.filter (Fin m) (fun j ↦ P j x)
          (Classical.decPred _) Finset.univ) : ℝ) 1 := by
  classical
  have hd : Measurable fun x : α ↦ max (#(@Finset.filter (Fin m) (fun j ↦ P j x)
      (Classical.decPred _) Finset.univ) : ℝ) 1 :=
    (show (fun x : α ↦ max (#(@Finset.filter (Fin m) (fun j ↦ P j x) (Classical.decPred _)
        Finset.univ) : ℝ) 1) = fun x ↦ max (∑ j : Fin m, if P j x then (1 : ℝ) else 0) 1 from
      funext fun x ↦ by simp [Finset.sum_boole]) ▸ (Finset.measurable_fun_sum Finset.univ fun j _ ↦
        Measurable.ite (hP j) measurable_const measurable_const).max measurable_const
  simp_rw [← sum_ite_bh_eq_card]; exact (measurable_bh_num q hp hP).div hd
private lemma measurable_randWeightedConformalPVal_joint {𝒳 𝒴 : Type*}
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] {n : ℕ} {w : 𝒳 → ℝ} (hw : Measurable w)
    {V : 𝒳 → 𝒴 → ℝ} (hV : Measurable (Function.uncurry V)) :
    Measurable fun p : (Fin (n + 1) → 𝒳 × 𝒴) × (((𝒳 × 𝒴) × 𝒴) × ℝ) ↦
      randWeightedConformalPVal w V p.1 p.2.1.1.1 p.2.1.2 p.2.2 := by
  let D := (Fin (n + 1) → 𝒳 × 𝒴) × (((𝒳 × 𝒴) × 𝒴) × ℝ)
  have hwi (i : Fin (n + 1)) : Measurable fun p : D ↦ w (p.1 i).1 :=
    hw.comp (measurable_fst.comp ((measurable_pi_apply i).comp measurable_fst))
  have hvi (i : Fin (n + 1)) : Measurable fun p : D ↦ V (p.1 i).1 (p.1 i).2 :=
    hV.comp ((measurable_pi_apply i).comp measurable_fst)
  have hwt : Measurable fun p : D ↦ w p.2.1.1.1 :=
    hw.comp (measurable_fst.comp (measurable_fst.comp (measurable_fst.comp measurable_snd)))
  have hvt : Measurable fun p : D ↦ V p.2.1.1.1 p.2.1.2 := hV.comp ((measurable_fst.comp
    (measurable_fst.comp (measurable_fst.comp measurable_snd))).prodMk (measurable_snd.comp
    (measurable_fst.comp measurable_snd)))
  simp_rw [randWeightedConformalPVal_def, randWeightedPValFromScores_def]
  exact ((Finset.measurable_fun_sum _ fun i _ ↦ Measurable.ite (measurableSet_lt (hvi i) hvt)
    (hwi i) measurable_const).add ((hwt.add (Finset.measurable_fun_sum _ fun i _ ↦ Measurable.ite
    (measurableSet_eq_fun (hvi i) hvt) (hwi i) measurable_const)).mul (measurable_snd.comp
    measurable_snd))).div ((Finset.measurable_fun_sum _ fun i _ ↦ hwi i).add hwt)
private lemma measurable_weightedConformalPVal_joint {𝒳 𝒴 : Type*}
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] {n : ℕ} {w : 𝒳 → ℝ} (hw : Measurable w)
    {V : 𝒳 → 𝒴 → ℝ} (hV : Measurable (Function.uncurry V)) :
    Measurable fun p : (Fin (n + 1) → 𝒳 × 𝒴) × ((𝒳 × 𝒴) × 𝒴) ↦
      weightedConformalPVal w V p.1 p.2.1.1 p.2.2 := by
  let D := (Fin (n + 1) → 𝒳 × 𝒴) × ((𝒳 × 𝒴) × 𝒴)
  have hwi (i : Fin (n + 1)) : Measurable fun p : D ↦ w (p.1 i).1 :=
    hw.comp (measurable_fst.comp ((measurable_pi_apply i).comp measurable_fst))
  have hvi (i : Fin (n + 1)) : Measurable fun p : D ↦ V (p.1 i).1 (p.1 i).2 :=
    hV.comp ((measurable_pi_apply i).comp measurable_fst)
  have hwt : Measurable fun p : D ↦ w p.2.1.1 :=
    hw.comp (measurable_fst.comp (measurable_fst.comp measurable_snd))
  have hvt : Measurable fun p : D ↦ V p.2.1.1 p.2.2 := hV.comp ((measurable_fst.comp
    (measurable_fst.comp measurable_snd)).prodMk (measurable_snd.comp measurable_snd))
  simp_rw [weightedConformalPVal_def, weightedPValFromScores_def]
  exact ((Finset.measurable_fun_sum _ fun i _ ↦ Measurable.ite (measurableSet_lt (hvi i) hvt)
    (hwi i) measurable_const).add hwt).div ((Finset.measurable_fun_sum _ fun i _ ↦ hwi i).add hwt)
private lemma tendsto_avg_indicator_fin_ae {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ν : Measure α} {Y : ℕ → Ω → α}
    (hY : ∀ j, Measurable (Y j)) (hmap : ∀ j, μ.map (Y j) = ν)
    (hindep : Pairwise fun j l ↦ IndepFun (Y j) (Y l) μ) {S : Set α} (hS : MeasurableSet S) :
    ∀ᵐ ω ∂μ, Tendsto (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ)⁻¹ *
      ∑ j : Fin (m + 1), S.indicator (1 : α → ℝ) (Y j ω)) atTop (𝓝 (ν.real S)) := by
  let g : α → ℝ := S.indicator 1; have hgm : Measurable g := measurable_const.indicator hS
  have hint : ∫ ω, g (Y 0 ω) ∂μ = ν.real S := by
    rw [show (fun ω ↦ g (Y 0 ω)) = (Y 0 ⁻¹' S).indicator 1 from rfl,
      integral_indicator_one (hY 0 hS), ← map_measureReal_apply (hY 0) hS, hmap 0]
  have hmg (j) : μ.map (g ∘ Y j) = μ.map (g ∘ Y 0) := by
    rw [← Measure.map_map hgm (hY j), ← Measure.map_map hgm (hY 0), hmap j, hmap 0]
  filter_upwards [strong_law_ae_real (fun j ω ↦ g (Y j ω)) (((integrable_const (1 : ℝ)).indicator
    hS).comp_measurable (hY 0)) (fun _ _ hjl ↦ (hindep hjl).comp hgm hgm) fun j ↦
    ⟨(hgm.comp (hY j)).aemeasurable, (hgm.comp (hY 0)).aemeasurable, hmg j⟩] with ω hω
  rw [hint] at hω; refine (hω.comp (tendsto_add_atTop_nat 1)).congr fun m ↦ ?_
  dsimp only [Function.comp_apply, g]
  rw [← Fin.sum_univ_eq_sum_range (fun j ↦ S.indicator (1 : α → ℝ) (Y j ω)) (m + 1), div_eq_inv_mul]
private lemma tendsto_integral_bounded_of_ae_tendsto {ι Ω : Type*} [MeasurableSpace Ω]
    {l : Filter ι} [l.IsCountablyGenerated] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : ι → Ω → ℝ} {L : ℝ} (hf_m : ∀ i, Measurable (f i)) (hf_b : ∀ i ω, 0 ≤ f i ω ∧ f i ω ≤ 1)
    (hae : ∀ᵐ ω ∂μ, Tendsto (fun i ↦ f i ω) l (𝓝 L)) : Tendsto (fun i ↦ ∫ ω, f i ω ∂μ) l (𝓝 L) :=
  (show (∫ _ : Ω, L ∂μ) = L by simp) ▸ tendsto_integral_filter_of_dominated_convergence
    (fun _ ↦ (1 : ℝ)) (Eventually.of_forall fun i ↦ (hf_m i).aestronglyMeasurable)
    (Eventually.of_forall fun i ↦ ae_of_all μ fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hf_b i ω).1]; exact (hf_b i ω).2)
    (integrable_const 1) hae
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
private lemma asympBHThreshold_pos_lt_one {𝒳 𝒴 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    (Q : Measure (𝒳 × 𝒴)) (Q_XYC : Measure ((𝒳 × 𝒴) × 𝒴)) [IsProbabilityMeasure Q_XYC]
    (V : 𝒳 → 𝒴 → ℝ) {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1)
    (hex : ∃ t' ∈ Set.Ioc (0 : ℝ) 1, asympBHRatio Q Q_XYC V t' < ENNReal.ofReal q) :
    0 < asympBHThreshold Q Q_XYC V q ∧ asympBHThreshold Q Q_XYC V q < 1 := by
  rw [asympBHThreshold_eq_sSup_le_mul Q Q_XYC V hq.1.le]; obtain ⟨t', hm, hlt⟩ := hex
  have hS : t' ∈ {t ∈ Set.Icc (0 : ℝ) 1 | t ≤ q * asympPValCDF Q Q_XYC V t} :=
    ⟨⟨hm.1.le, hm.2⟩, ((asympBHRatio_lt_iff Q Q_XYC V hq.1 hm.1).mp hlt).le⟩
  exact ⟨hm.1.trans_le (le_csSup ⟨1, fun _ ht ↦ ht.1.2⟩ hS), (csSup_le ⟨t', hS⟩ fun t ht ↦ by
    nlinarith [asympPValCDF_le_one Q Q_XYC V t, ht.2, hq.1]).trans_lt hq.2⟩
private lemma bddAbove_weighted_err {𝒳 𝒴 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    (Q : Measure (𝒳 × 𝒴)) {w : 𝒳 → ℝ} (hw_nn : ∀ x, 0 ≤ w x) (V : 𝒳 → 𝒴 → ℝ) (M : ℝ)
    {n : ℕ} (z_cal : Fin (n + 1) → 𝒳 × 𝒴) :
    BddAbove {d : ℝ | ∃ v : ℝ, ∃ w₀ ∈ Set.Icc (0 : ℝ) M, d = |weightedPValFromScores
      (fun i : Fin (n + 1) ↦ w (z_cal i).1) (fun i : Fin (n + 1) ↦ V (z_cal i).1 (z_cal i).2) w₀ v
      - cdf (Q.map (Function.uncurry V)) v|} := by
  refine ⟨2, ?_⟩; rintro _ ⟨v, w₀, hw₀, rfl⟩
  have h0 : 0 ≤ weightedPValFromScores (fun i : Fin (n + 1) ↦ w (z_cal i).1)
      (fun i : Fin (n + 1) ↦ V (z_cal i).1 (z_cal i).2) w₀ v := by
    rw [weightedPValFromScores_def]; exact div_nonneg (add_nonneg (Finset.sum_nonneg fun _ _ ↦ by
      split_ifs; exacts [hw_nn _, le_rfl]) hw₀.1) (add_nonneg (Finset.sum_nonneg fun _ _ ↦
        hw_nn _) hw₀.1)
  have h1 := (weightedPValFromScores_le_tieInclusivePValFromScores (fun i ↦ hw_nn (z_cal i).1)
    (fun i : Fin (n + 1) ↦ V (z_cal i).1 (z_cal i).2) hw₀.1 v).trans
    (tieInclusivePValFromScores_le_one (fun i ↦ hw_nn (z_cal i).1) _ hw₀.1 v)
  exact abs_le.mpr ⟨by linarith [cdf_le_one (Q.map (Function.uncurry V)) v],
    by linarith [cdf_nonneg (Q.map (Function.uncurry V)) v]⟩
private lemma limsup_ereal_le_of_eventually_le {ι : Type*} {l : Filter ι} {f : ι → ℝ} {q : ℝ}
    (hev : ∀ ε > 0, ∀ᶠ i in l, f i ≤ q + ε) :
    Filter.limsup (fun i ↦ (f i : EReal)) l ≤ (q : EReal) := by
  rw [Filter.limsup_le_iff]; intro y hy; rcases eq_top_or_lt_top y with rfl | hy_top
  · exact Eventually.of_forall fun i ↦ EReal.coe_lt_top (f i)
  · lift y to ℝ using ⟨hy_top.ne, (lt_of_le_of_lt (EReal.bot_lt_coe q).le hy).ne'⟩
    filter_upwards [hev ((y - q) / 2) (by linarith [EReal.coe_lt_coe_iff.mp hy])] with i hi
    exact EReal.coe_lt_coe_iff.mpr (by linarith [EReal.coe_lt_coe_iff.mp hy])
end InternalHelpers

/-! ### Generic asymptotic convergence and threshold helpers -/
section GenericEngine
private lemma integral_bh_fdr_of_ae {γ Ω : Type*} [MeasurableSpace γ] [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Y_test : ℕ → Ω → γ} (hY : ∀ j, Measurable (Y_test j))
    (p_emp : ℕ → Ω → ℕ → ℝ) (hp_m : ∀ n j, Measurable fun ω ↦ p_emp n ω j) {q L : ℝ} (hq : 0 ≤ q)
    (is_null : γ → Prop) (hnull_m : MeasurableSet {g | is_null g})
    (hae : ∀ᵐ ω ∂μ, Tendsto (fun mn : ℕ × ℕ ↦ selectiveFDP (bhRejectionSet q fun j : Fin (mn.1 + 1)
        ↦ p_emp mn.2 ω j) (@Finset.filter (Fin (mn.1 + 1)) (fun j ↦ is_null (Y_test j ω))
        (Classical.decPred _) Finset.univ)) (atTop ×ˢ atTop) (𝓝 L)) :
    Tendsto (fun mn : ℕ × ℕ ↦ selectiveFDR μ (fun ω ↦ bhRejectionSet q fun j : Fin (mn.1 + 1) ↦
        p_emp mn.2 ω j) (fun ω ↦ @Finset.filter (Fin (mn.1 + 1)) (fun j ↦ is_null (Y_test j ω))
        (Classical.decPred _) Finset.univ)) (atTop ×ˢ atTop) (𝓝 L) := by
  simp_rw [selectiveFDR_def]
  exact tendsto_integral_bounded_of_ae_tendsto (fun mn ↦ measurable_selectiveFDP_bh hq
    (fun j ↦ hp_m mn.2 j) (fun j ↦ hY j hnull_m))
    (fun _ _ ↦ ⟨selectiveFDP_nonneg _ _, selectiveFDP_le_one _ _⟩) hae
private lemma integral_bh_power_of_ae {γ Ω : Type*} [MeasurableSpace γ] [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Y_test : ℕ → Ω → γ} (hY : ∀ j, Measurable (Y_test j))
    (p_emp : ℕ → Ω → ℕ → ℝ) (hp_m : ∀ n j, Measurable fun ω ↦ p_emp n ω j) {q L : ℝ}
    (is_alt : γ → Prop) (halt_m : MeasurableSet {g | is_alt g})
    (hae : ∀ᵐ ω ∂μ, Tendsto (fun mn : ℕ × ℕ ↦ (#(bhRejectionSet q (fun j : Fin (mn.1 + 1) ↦
        p_emp mn.2 ω j) ∩ @Finset.filter (Fin (mn.1 + 1)) (fun j ↦ is_alt (Y_test j ω))
          (Classical.decPred _) Finset.univ) : ℝ) / max (#(@Finset.filter (Fin (mn.1 + 1))
        (fun j ↦ is_alt (Y_test j ω)) (Classical.decPred _) Finset.univ) : ℝ) 1)
      (atTop ×ˢ atTop) (𝓝 L)) :
    Tendsto (fun mn : ℕ × ℕ ↦ selectivePower μ (fun ω ↦ bhRejectionSet q fun j : Fin (mn.1 + 1) ↦
        p_emp mn.2 ω j) (fun ω ↦ @Finset.filter (Fin (mn.1 + 1)) (fun j ↦ is_alt (Y_test j ω))
        (Classical.decPred _) Finset.univ)) (atTop ×ˢ atTop) (𝓝 L) := by
  simp_rw [selectivePower_def]
  exact tendsto_integral_bounded_of_ae_tendsto (fun mn ↦ measurable_selectivePower_bh q
    (fun j ↦ hp_m mn.2 j) (fun j ↦ hY j halt_m)) (fun _ _ ↦ ⟨div_nonneg (Nat.cast_nonneg _)
      (by positivity), (div_le_one (by positivity)).mpr ((Nat.cast_le.mpr (Finset.card_le_card
      Finset.inter_subset_right)).trans (le_max_left _ 1))⟩) hae
private lemma upper_gap_above_threshold (ν : Measure ℝ) {q t_star : ℝ}
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) (ht : t_star = sSup {t ∈ Set.Icc (0 : ℝ) 1 | t ≤ q * cdf ν t}) :
    ∀ a ∈ Set.Ioo t_star 1, ∃ γ > 0, ∃ δ₀ > 0, ∀ t ∈ Set.Icc a 1, q * cdf ν (t + δ₀) ≤ t - γ := by
  intro a ha; have ht_nn : 0 ≤ t_star := ht ▸ le_csSup ⟨1, fun _ h ↦ h.1.2⟩
    ⟨⟨le_rfl, zero_le_one⟩, mul_nonneg hq.1.le (cdf_nonneg ν 0)⟩
  have hpt (s : ℝ) (hs : s ∈ Set.Icc a 1) :
      ∃ r > 0, ∃ γs > 0, ∀ t ∈ Set.Ioo (s - r) (s + r), q * cdf ν (t + r) ≤ t - γs := by
    have hs_strict : q * cdf ν s < s := by
      by_contra hle; push Not at hle
      have h_le : s ≤ t_star := by
        rw [ht]; exact le_csSup ⟨1, fun _ h ↦ h.1.2⟩ ⟨⟨by linarith [ha.1, hs.1], hs.2⟩, hle⟩
      linarith [ha.1, hs.1, h_le]
    set gap := s - q * cdf ν s
    obtain ⟨r₁, hr₁_pos, hr₁⟩ := Metric.continuousWithinAt_iff.mp ((cdf ν).right_continuous s)
      (gap / (4 * q)) (div_pos (sub_pos.mpr hs_strict) (by linarith [hq.1]))
    set r := min (r₁ / 3) (gap / 4)
    have hr_pos : 0 < r := lt_min (by positivity) (div_pos (sub_pos.mpr hs_strict) (by norm_num))
    refine ⟨r, hr_pos, gap / 4, div_pos (sub_pos.mpr hs_strict) (by norm_num), fun t ht ↦ ?_⟩
    have hc := hr₁ (x := s + 2 * r) (Set.mem_Ici.mpr (by linarith)) (by
      rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (by linarith)]
      linarith [min_le_left (r₁ / 3) (gap / 4)])
    rw [Real.dist_eq] at hc; have htr : t + r ≤ s + 2 * r := by linarith [ht.2]
    have hcdf_ub : cdf ν (t + r) ≤ cdf ν s + gap / (4 * q) :=
      (monotone_cdf ν htr).trans (by linarith [(abs_lt.mp hc).2])
    have hm := mul_le_mul_of_nonneg_left hcdf_ub hq.1.le
    have hcalc : q * (cdf ν s + gap / (4 * q)) = q * cdf ν s + gap / 4 := by field_simp [hq.1.ne']
    linarith [ht.1, min_le_right (r₁ / 3) (gap / 4)]
  choose r hr_pos γs hγs_pos hball using fun s : {x // x ∈ Set.Icc a 1} ↦ hpt s.1 s.2
  obtain ⟨F, hF⟩ := isCompact_Icc.elim_finite_subcover (fun s : {x // x ∈ Set.Icc a 1} ↦
    Set.Ioo (s.1 - r s) (s.1 + r s)) (fun _ ↦ isOpen_Ioo) (fun x hx ↦ mem_iUnion.mpr
    ⟨⟨x, hx⟩, mem_Ioo.mpr ⟨by linarith [hr_pos ⟨x, hx⟩], by linarith [hr_pos ⟨x, hx⟩]⟩⟩)
  have hF_ne : F.Nonempty := by
    by_contra h0; rw [Finset.not_nonempty_iff_eq_empty] at h0
    have := hF ⟨le_rfl, ha.2.le⟩; simp [h0] at this
  refine ⟨F.inf' hF_ne γs, (Finset.lt_inf'_iff hF_ne).mpr fun s _ ↦ hγs_pos s, F.inf' hF_ne r,
    (Finset.lt_inf'_iff hF_ne).mpr fun s _ ↦ hr_pos s, fun t ht ↦ ?_⟩
  obtain ⟨s, hsF, hts⟩ := mem_iUnion₂.mp (hF ht)
  have := monotone_cdf ν (show t + F.inf' hF_ne r ≤ t + r s by linarith [Finset.inf'_le r hsF])
  nlinarith [hq.1, hball s t hts, Finset.inf'_le γs hsF]

section GenericThresh
variable {γ Ω : Type*} [MeasurableSpace γ] [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {ν_test : Measure γ} [IsProbabilityMeasure ν_test]
  {Y_test : ℕ → Ω → γ} (hY : ∀ j, Measurable (Y_test j)) (hmap : ∀ j, μ.map (Y_test j) = ν_test)
  (hindep : Pairwise fun j l ↦ IndepFun (Y_test j) (Y_test l) μ)
  {φ : γ → ℝ} (hφ : Measurable φ) (p_emp : ℕ → Ω → ℕ → ℝ) (hunif : ∀ᵐ ω ∂μ, ∀ η > 0,
    ∀ᶠ n : ℕ in atTop, ∀ j : ℕ, |p_emp n ω j - φ (Y_test j ω)| < η) {q t_star : ℝ}
include hY hmap hindep hφ hunif
private lemma tendsto_avg_pval_le_threshold_inter_ae (hτ : ∀ᵐ ω ∂μ, Tendsto (fun mn : ℕ × ℕ ↦
      storeyBHThreshold q (fun j : Fin (mn.1 + 1) ↦ p_emp mn.2 ω j)) (atTop ×ˢ atTop) (𝓝 t_star))
    (hzero : ν_test.real {g | φ g = t_star} = 0) {A : Set γ} (hA : MeasurableSet A) :
    ∀ᵐ ω ∂μ, Tendsto (fun mn : ℕ × ℕ ↦ ((mn.1 + 1 : ℕ) : ℝ)⁻¹ * ∑ j : Fin (mn.1 + 1),
        @ite ℝ (p_emp mn.2 ω j ≤ storeyBHThreshold q (fun l : Fin (mn.1 + 1) ↦ p_emp mn.2 ω l) ∧
            Y_test j ω ∈ A) (Classical.propDecidable _) 1 0)
      (atTop ×ˢ atTop) (𝓝 (ν_test.real ({g | φ g ≤ t_star} ∩ A))) := by
  classical
  let η (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)
  let Slo (k : ℕ) : Set γ := {g | φ g ≤ t_star - η k} ∩ A
  let Shi (k : ℕ) : Set γ := {g | φ g ≤ t_star + η k} ∩ A
  have hηp (k : ℕ) : 0 < η k := by positivity
  have hηa : Antitone η := fun _ _ hab ↦ one_div_le_one_div_of_le (by positivity) (by gcongr)
  have h_iU : (⋃ k : ℕ, Slo k) = {g | φ g < t_star} ∩ A := by
    ext g; simp only [mem_iUnion, mem_inter_iff, mem_ofPred_eq, Slo]
    exact ⟨fun ⟨k, h1, h2⟩ ↦ ⟨lt_of_le_of_lt h1 (sub_lt_self t_star (hηp k)), h2⟩,
      fun ⟨hlt, hAg⟩ ↦ let ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt)
        ⟨k, by dsimp [η]; linarith, hAg⟩⟩
  have h_iI : (⋂ k : ℕ, Shi k) = {g | φ g ≤ t_star} ∩ A := by
    ext g; simp only [mem_iInter, mem_inter_iff, mem_ofPred_eq, Shi]
    exact ⟨fun hg ↦ ⟨le_of_forall_pos_le_add fun ε hε ↦ let ⟨k, hk⟩ := exists_nat_one_div_lt hε
      (hg k).1.trans (add_le_add_right hk.le t_star), (hg 0).2⟩,
      fun ⟨h1, h2⟩ k ↦ ⟨le_trans h1 (le_add_of_nonneg_right (hηp k).le), h2⟩⟩
  have h_lt_eq : ν_test.real ({g | φ g < t_star} ∩ A) = ν_test.real ({g | φ g ≤ t_star} ∩ A) := by
    have hu : {g | φ g ≤ t_star} ∩ A = ({g | φ g < t_star} ∩ A) ∪ ({g | φ g = t_star} ∩ A) := by
      ext g; simp only [mem_inter_iff, mem_union, mem_ofPred_eq, le_iff_lt_or_eq]; tauto
    have hdisj : Disjoint ({g | φ g < t_star} ∩ A) ({g | φ g = t_star} ∩ A) :=
      Set.disjoint_left.mpr fun _ ⟨h1, _⟩ ⟨h2, _⟩ ↦ ne_of_lt h1 h2
    symm; rw [hu, measureReal_union hdisj ((measurableSet_eq_fun hφ measurable_const).inter hA)
      (measure_ne_top _ _) (measure_ne_top _ _), le_antisymm ((measureReal_mono
      inter_subset_left).trans hzero.le) measureReal_nonneg, add_zero]
  have hL_lo : Tendsto (fun k ↦ ν_test.real (Slo k)) atTop (𝓝 (ν_test.real
      ({g | φ g ≤ t_star} ∩ A))) := h_lt_eq ▸ h_iU ▸ (ENNReal.tendsto_toReal (measure_ne_top
    ν_test _)).comp (tendsto_measure_iUnion_atTop fun _ _ hab _ ⟨h1, h2⟩ ↦
    ⟨le_trans h1 (sub_le_sub_left (hηa hab) t_star), h2⟩)
  have hL_hi : Tendsto (fun k ↦ ν_test.real (Shi k)) atTop (𝓝 (ν_test.real
      ({g | φ g ≤ t_star} ∩ A))) := h_iI ▸ (ENNReal.tendsto_toReal (measure_ne_top
    ν_test _)).comp (tendsto_measure_iInter_atTop (fun k ↦ ((measurableSet_le hφ (measurable_const :
    Measurable fun _ ↦ t_star + η k)).inter hA).nullMeasurableSet) (fun _ _ hab _ ⟨h1, h2⟩ ↦
    ⟨le_trans h1 (add_le_add_right (hηa hab) t_star), h2⟩) ⟨0, measure_ne_top ν_test _⟩)
  filter_upwards [hunif, hτ, ae_all_iff.mpr fun k ↦ tendsto_avg_indicator_fin_ae hY hmap hindep
    ((measurableSet_le hφ (measurable_const : Measurable fun _ ↦ t_star - η k)).inter hA),
    ae_all_iff.mpr fun k ↦ tendsto_avg_indicator_fin_ae hY hmap hindep ((measurableSet_le hφ
      (measurable_const : Measurable fun _ ↦ t_star + η k)).inter hA)] with ω hω_u hω_τ hω_lo hω_hi
  rw [Metric.tendsto_nhds]; intro ε hε; set L := ν_test.real ({g | φ g ≤ t_star} ∩ A)
  obtain ⟨k, _, _⟩ := ((hL_lo.eventually (Ioi_mem_nhds (by linarith : L - ε / 2 < L))).and
    (hL_hi.eventually (Iio_mem_nhds (by linarith : L < L + ε / 2)))).exists
  have h_m := (tendsto_fst : Tendsto (Prod.fst : ℕ × ℕ → ℕ) (atTop ×ˢ atTop) atTop).eventually
    (((hω_lo k).eventually (Ioi_mem_nhds (by linarith : L - ε < ν_test.real (Slo k)))).and
    ((hω_hi k).eventually (Iio_mem_nhds (by linarith : ν_test.real (Shi k) < L + ε))))
  filter_upwards [h_m, (tendsto_snd : Tendsto (Prod.snd : ℕ × ℕ → ℕ) (atTop ×ˢ atTop)
    atTop).eventually (hω_u (η k / 2) (half_pos (hηp k))),
    hω_τ.eventually (Metric.ball_mem_nhds t_star (half_pos (hηp k)))]
    with ⟨m, n⟩ ⟨hm_lo, hm_hi⟩ hn_u hτ_mn
  dsimp only at hm_lo hm_hi hn_u; rw [Real.dist_eq] at hτ_mn
  set τ := storeyBHThreshold q (fun j : Fin (m + 1) ↦ p_emp n ω j)
  have h_lo : ((m + 1 : ℕ) : ℝ)⁻¹ * ∑ j : Fin (m + 1), (Slo k).indicator (1 : γ → ℝ) (Y_test j ω)
      ≤ ((m + 1 : ℕ) : ℝ)⁻¹ * ∑ j : Fin (m + 1),
        @ite ℝ (p_emp n ω j ≤ τ ∧ Y_test j ω ∈ A) (Classical.propDecidable _) 1 0 := by
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) (by positivity)
    by_cases hj : Y_test j ω ∈ Slo k
    · have hφ_le : φ (Y_test j ω) ≤ t_star - η k := hj.1
      have hp : p_emp n ω j ≤ τ := by
        have := (abs_lt.mp (hn_u j)).2; have := (abs_lt.mp hτ_mn).1; linarith
      rw [indicator_of_mem hj, Pi.one_apply]; split_ifs with h; exacts [le_rfl, absurd ⟨hp, hj.2⟩ h]
    · rw [indicator_of_notMem hj]; split_ifs <;> norm_num
  have h_hi : ((m + 1 : ℕ) : ℝ)⁻¹ * ∑ j : Fin (m + 1), (@ite ℝ (p_emp n ω j ≤ τ ∧ Y_test j ω ∈ A)
        (Classical.propDecidable _) 1 0) ≤
      ((m + 1 : ℕ) : ℝ)⁻¹ * ∑ j : Fin (m + 1), (Shi k).indicator (1 : γ → ℝ) (Y_test j ω) := by
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) (by positivity)
    split_ifs with hj
    · have hφ_le : φ (Y_test j ω) ≤ t_star + η k := by
        have := (abs_lt.mp (hn_u j)).1; have := (abs_lt.mp hτ_mn).2; linarith [hj.1]
      rw [indicator_of_mem (⟨hφ_le, hj.2⟩ : Y_test j ω ∈ Shi k), Pi.one_apply]
    · exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
  rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩
private lemma tendsto_bh_fdp_ae_of_threshold (hq : q ∈ Set.Ioo (0 : ℝ) 1) (ht_pos : 0 < t_star)
    (ht_fp : t_star = q * ν_test.real {g | φ g ≤ t_star}) (hτ : ∀ᵐ ω ∂μ, Tendsto (fun mn : ℕ × ℕ ↦
      storeyBHThreshold q (fun j : Fin (mn.1 + 1) ↦ p_emp mn.2 ω j)) (atTop ×ˢ atTop) (𝓝 t_star))
    (hzero : ν_test.real {g | φ g = t_star} = 0) (is_null : γ → Prop)
    (hnull_m : MeasurableSet {g | is_null g}) : ∀ᵐ ω ∂μ, Tendsto (fun mn : ℕ × ℕ ↦ selectiveFDP
      (bhRejectionSet q fun j : Fin (mn.1 + 1) ↦ p_emp mn.2 ω j)
      (@Finset.filter (Fin (mn.1 + 1)) (fun j ↦ is_null (Y_test j ω)) (Classical.decPred _)
        Finset.univ)) (atTop ×ˢ atTop)
    (𝓝 (ν_test.real {g | φ g ≤ t_star ∧ is_null g} / ν_test.real {g | φ g ≤ t_star})) := by
  classical
  filter_upwards [hτ, tendsto_avg_pval_le_threshold_inter_ae hY hmap hindep hφ p_emp hunif hτ
    hzero hnull_m] with ω hω_τ hω_num
  have heq : q * (ν_test.real ({g | φ g ≤ t_star} ∩ {g | is_null g}) / t_star) =
      ν_test.real {g | φ g ≤ t_star ∧ is_null g} / ν_test.real {g | φ g ≤ t_star} := by
    rw [← mul_div_cancel_left₀ (ν_test.real {g | φ g ≤ t_star}) hq.1.ne', ← ht_fp, Set.ofPred_and]
    field_simp [hq.1.ne', ht_pos.ne']
  refine (heq ▸ ((hω_num.div hω_τ ht_pos.ne').const_mul q)).congr' ?_
  filter_upwards [hω_τ.eventually (Ioi_mem_nhds ht_pos)] with ⟨m, n⟩ hpos
  rw [selectiveFDP_bhRejectionSet_eq_of_storeyBHThreshold_pos (Nat.succ_pos m) ⟨hq.1, hq.2.le⟩
    (fun j : Fin (m + 1) ↦ p_emp n ω j) _ hpos]
  refine congrArg (fun s ↦ q * ((((m + 1 : ℕ) : ℝ)⁻¹ * ∑ j : Fin (m + 1), s j) / _))
    (funext fun j ↦ ?_)
  dsimp only; split_ifs with ha hb hb <;> simp only [Finset.mem_filter, Finset.mem_univ,
    true_and] at ha hb <;> tauto
private lemma tendsto_bh_power_ae_of_threshold (hq : q ∈ Set.Ioo (0 : ℝ) 1)
    (hτ : ∀ᵐ ω ∂μ, Tendsto (fun mn : ℕ × ℕ ↦
      storeyBHThreshold q (fun j : Fin (mn.1 + 1) ↦ p_emp mn.2 ω j)) (atTop ×ˢ atTop) (𝓝 t_star))
    (hzero : ν_test.real {g | φ g = t_star} = 0) (is_alt : γ → Prop)
    (halt_m : MeasurableSet {g | is_alt g}) (halt_pos : 0 < ν_test.real {g | is_alt g}) :
    ∀ᵐ ω ∂μ, Tendsto (fun mn : ℕ × ℕ ↦ (#(bhRejectionSet q (fun j : Fin (mn.1 + 1) ↦ p_emp mn.2 ω j)
          ∩ @Finset.filter (Fin (mn.1 + 1)) (fun j ↦ is_alt (Y_test j ω)) (Classical.decPred _)
            Finset.univ) : ℝ) / max (#(@Finset.filter (Fin (mn.1 + 1))
          (fun j ↦ is_alt (Y_test j ω)) (Classical.decPred _) Finset.univ) : ℝ) 1) (atTop ×ˢ atTop)
      (𝓝 (ν_test.real {g | φ g ≤ t_star ∧ is_alt g} / ν_test.real {g | is_alt g})) := by
  classical
  filter_upwards [tendsto_avg_pval_le_threshold_inter_ae hY hmap hindep hφ p_emp hunif hτ hzero
    halt_m, tendsto_avg_indicator_fin_ae hY hmap hindep halt_m] with ω hω_num hω_den
  have hden := hω_den.comp (tendsto_fst : Tendsto (Prod.fst : ℕ × ℕ → ℕ) (atTop ×ˢ atTop) atTop)
  rw [Set.ofPred_and]; refine (hω_num.div hden halt_pos.ne').congr' ?_
  filter_upwards [hden.eventually (Ioi_mem_nhds halt_pos)] with ⟨m, n⟩ hpos
  let H1 := @Finset.filter (Fin (m + 1)) (fun j ↦ is_alt (Y_test j ω)) (Classical.decPred _)
    Finset.univ
  have hm_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have hsum_eq : (∑ j : Fin (m + 1), {g | is_alt g}.indicator (1 : γ → ℝ) (Y_test j ω)) =
      (#H1 : ℝ) := by
    simp_rw [Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply, Finset.sum_boole]; congr 1
  have h1_le : (1 : ℝ) ≤ (#H1 : ℝ) := by
    dsimp only [Function.comp_apply] at hpos
    have h0 : (0 : ℝ) < (#H1 : ℝ) := by
      rw [← hsum_eq]; have h1 := mul_pos hm_pos hpos
      rwa [← mul_assoc, mul_inv_cancel₀ hm_pos.ne', one_mul] at h1
    exact_mod_cast Nat.cast_pos.mp h0
  have hnum_eq : (∑ j : Fin (m + 1), @ite ℝ (p_emp n ω j ≤ storeyBHThreshold q
        (fun l : Fin (m + 1) ↦ p_emp n ω l) ∧ is_alt (Y_test j ω)) (Classical.propDecidable _) 1 0)
      = (#(bhRejectionSet q (fun j : Fin (m + 1) ↦ p_emp n ω j) ∩ H1) : ℝ) := by
    rw [bhRejectionSet_eq_filter_storeyBHThreshold ⟨hq.1, hq.2.le⟩ _, ← sum_ite_bh_eq_card]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; split_ifs with ha hb hb <;>
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, H1] at ha hb ⊢ <;> tauto
  dsimp only [Pi.div_apply, Function.comp_apply]; rw [hsum_eq, hnum_eq, max_eq_left h1_le]
  field_simp [hm_pos.ne']; dsimp only [H1]
private lemma tendsto_storeyBHThreshold_of_unif (hq : q ∈ Set.Ioo (0 : ℝ) 1) (ht_pos : 0 < t_star)
    (ht_lt1 : t_star < 1)
    (ht_eq : t_star = sSup {t ∈ Set.Icc (0 : ℝ) 1 | t ≤ q * cdf (ν_test.map φ) t})
    (hleft : ∀ ε > 0, ∃ t ∈ Set.Ioo (t_star - ε) t_star, t < q * cdf (ν_test.map φ) t) :
    ∀ᵐ ω ∂μ, Tendsto (fun mn : ℕ × ℕ ↦
        storeyBHThreshold q (fun j : Fin (mn.1 + 1) ↦ p_emp mn.2 ω j))
      (atTop ×ˢ atTop) (𝓝 t_star) := by
  let ν := ν_test.map φ; have hν_prob : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff hφ.aemeasurable).mpr inferInstance
  let X_inf (j : ℕ) (ω : Ω) : ℝ := φ (Y_test j ω)
  have hX_m (j) : Measurable (X_inf j) := hφ.comp (hY j)
  have hX_map (j) : μ.map (X_inf j) = ν := by
    rw [show X_inf j = φ ∘ Y_test j from rfl, ← Measure.map_map hφ (hY j), hmap j]
  have h_gap := upper_gap_above_threshold ν hq ht_eq
  filter_upwards [hunif, tendsto_sSup_abs_empiricalCdf_sub_cdf_ae hX_m hX_map
    (fun _ _ hjl ↦ (hindep hjl).comp hφ hφ)] with ω hω_u hω_ks
  rw [Metric.tendsto_nhds]; intro ε hε
  set ε₀ := min (ε / 2) (min (t_star / 2) ((1 - t_star) / 2))
  have hε₀_pos : 0 < ε₀ := lt_min (half_pos hε) (lt_min (half_pos ht_pos) (by linarith))
  have hε₀_t : ε₀ ≤ t_star / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hε₀_1 : ε₀ ≤ (1 - t_star) / 2 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨t₁, ht₁_Ioo, ht₁_lt⟩ := hleft ε₀ hε₀_pos
  set η_l := min ((t_star - t₁) / 2) ((q * cdf ν t₁ - t₁) / 2)
  have hη_l_pos : 0 < η_l := lt_min (by linarith [ht₁_Ioo.2]) (by linarith)
  have hη_l1 : η_l ≤ (t_star - t₁) / 2 := min_le_left _ _
  have hη_l2 : η_l ≤ (q * cdf ν t₁ - t₁) / 2 := min_le_right _ _; set t₂ := t₁ + η_l
  obtain ⟨γ_u, hγ_u_pos, δ_u, hδ_u_pos, h_upper⟩ := h_gap (t_star + ε₀) ⟨by linarith, by linarith⟩
  have h2q : 0 < 2 * q := by linarith [hq.1]
  rw [Filter.eventually_prod_iff]
  refine ⟨_, hω_ks.eventually (Metric.ball_mem_nhds 0 (lt_min (div_pos (by linarith :
      0 < q * cdf ν t₁ - t₂) h2q) (div_pos hγ_u_pos h2q))),
    _, hω_u (min η_l δ_u) (lt_min hη_l_pos hδ_u_pos), fun {m} hm {n} hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero] at hm
  set ks := sSup (Set.range fun s : ℝ ↦ |empiricalCdf (fun j ↦ X_inf j ω) m s - cdf ν s|)
  have hbdd :
      BddAbove (Set.range fun s : ℝ ↦ |empiricalCdf (fun j ↦ X_inf j ω) m s - cdf ν s|) := by
    refine ⟨1, ?_⟩; rintro _ ⟨s, rfl⟩; rw [empiricalCdf_eq_empiricalCdfOfFintype]
    have h0 := empiricalCdfOfFintype_nonneg (fun j : Fin (m + 1) ↦ X_inf j ω) s
    have h1 := empiricalCdfOfFintype_le_one (fun j : Fin (m + 1) ↦ X_inf j ω) s
    exact abs_le.mpr ⟨by linarith [cdf_le_one ν s], by linarith [cdf_nonneg ν s]⟩
  have hks_lt : ks < min ((q * cdf ν t₁ - t₂) / (2 * q)) (γ_u / (2 * q)) := by
    rwa [abs_of_nonneg ((abs_nonneg _).trans (le_csSup hbdd ⟨0, rfl⟩))] at hm
  have hemp_eq (s : ℝ) : empiricalCdf (fun j ↦ X_inf j ω) m s =
      ((m + 1 : ℕ) : ℝ)⁻¹ * ∑ j : Fin (m + 1), if X_inf j ω ≤ s then (1 : ℝ) else 0 := by
    rw [empiricalCdf_eq_empiricalCdfOfFintype, empiricalCdfOfFintype_apply, Fintype.card_fin]
    exact congrArg _ (Finset.sum_congr rfl fun _ _ ↦ by simp [Set.indicator_apply])
  let qVec : Fin (m + 1) → ℝ := fun j ↦ p_emp n ω j
  have hm_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have hlb : t₂ ≤ storeyBHThreshold q qVec := by
    refine le_storeyBHThreshold_of_le qVec ⟨by linarith [ht₁_Ioo.1], by linarith [ht₁_Ioo.2]⟩ ?_
    have he1 : cdf ν t₁ - ks ≤ empiricalCdf (fun j ↦ X_inf j ω) m t₁ := by
      linarith [(abs_le.mp (le_csSup hbdd ⟨t₁, rfl⟩)).1]
    have he2 : empiricalCdf (fun j ↦ X_inf j ω) m t₁ ≤
        ((m + 1 : ℕ) : ℝ)⁻¹ * ∑ j : Fin (m + 1), if qVec j ≤ t₂ then (1 : ℝ) else 0 := by
      rw [hemp_eq]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) (by positivity)
      have := lt_of_lt_of_le (abs_lt.mp (hn j)).2 (min_le_left η_l δ_u)
      split_ifs with ha hb hb; exacts [le_rfl, absurd (by dsimp [qVec]; linarith) hb,
        zero_le_one, le_rfl]
    have hks1 : q * ks < (q * cdf ν t₁ - t₂) / 2 := by
      have hlt := lt_of_lt_of_le hks_lt (min_le_left _ _); rw [lt_div_iff₀ h2q] at hlt; linarith
    have havg : t₂ ≤ q * (((m + 1 : ℕ) : ℝ)⁻¹ * ∑ j : Fin (m + 1),
        if qVec j ≤ t₂ then (1 : ℝ) else 0) := (by linarith : t₂ ≤ q * (cdf ν t₁ - ks)).trans
      (mul_le_mul_of_nonneg_left (he1.trans he2) hq.1.le)
    have hmul := mul_le_mul_of_nonneg_left havg hm_pos.le
    rwa [← mul_assoc, mul_comm ((m + 1 : ℕ) : ℝ) q, mul_assoc, mul_inv_cancel_left₀ hm_pos.ne']
      at hmul
  have hub : storeyBHThreshold q qVec ≤ t_star + ε₀ := by
    rw [storeyBHThreshold_def]
    have h0 : 0 ∈ {t ∈ Set.Icc (0 : ℝ) 1 | ((m + 1 : ℕ) : ℝ) * t ≤ q *
        ∑ j : Fin (m + 1), if qVec j ≤ t then (1 : ℝ) else 0} := ⟨⟨le_rfl, zero_le_one⟩, by
      rw [mul_zero]; exact mul_nonneg hq.1.le
        (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num)⟩
    refine csSup_le ⟨0, h0⟩ fun t ht ↦ ?_; by_contra hgt; push Not at hgt
    have he1 : ((m + 1 : ℕ) : ℝ)⁻¹ * (∑ j : Fin (m + 1), if qVec j ≤ t then (1 : ℝ) else 0) ≤
        empiricalCdf (fun j ↦ X_inf j ω) m (t + δ_u) := by
      rw [hemp_eq]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) (by positivity)
      have hdiff : φ (Y_test j ω) - p_emp n ω j < δ_u := by
        linarith [(abs_lt.mp (hn j)).1, min_le_right η_l δ_u]
      split_ifs with ha hb hb; exacts [le_rfl, absurd (by dsimp [qVec] at ha; linarith) hb,
        zero_le_one, le_rfl]
    have he2 : empiricalCdf (fun j ↦ X_inf j ω) m (t + δ_u) ≤ cdf ν (t + δ_u) + ks := by
      linarith [(abs_le.mp (le_csSup hbdd ⟨t + δ_u, rfl⟩)).2]
    have hks2 : q * ks < γ_u / 2 := by
      have hlt := lt_of_lt_of_le hks_lt (min_le_right _ _); rw [lt_div_iff₀ h2q] at hlt; linarith
    have hup := h_upper t ⟨hgt.le, ht.1.2⟩
    have havg : q * (((m + 1 : ℕ) : ℝ)⁻¹ * ∑ j : Fin (m + 1),
        if qVec j ≤ t then (1 : ℝ) else 0) < t := by
      have hq1 := mul_le_mul_of_nonneg_left (he1.trans he2) hq.1.le; linarith
    have hmul := mul_lt_mul_of_pos_left havg hm_pos
    rw [← mul_assoc, mul_comm ((m + 1 : ℕ) : ℝ) q, mul_assoc, mul_inv_cancel_left₀ hm_pos.ne']
      at hmul; linarith [ht.2]
  dsimp only; change |storeyBHThreshold q qVec - t_star| < ε; rw [abs_lt]
  exact ⟨by linarith [min_le_left (ε / 2) (min (t_star / 2) ((1 - t_star) / 2)), ht₁_Ioo.1],
    by linarith [min_le_left (ε / 2) (min (t_star / 2) ((1 - t_star) / 2))]⟩
end GenericThresh

private lemma fixed_cal_bh_fdr_le_of_pit {γ : Type*} [MeasurableSpace γ]
    (ν : Measure γ) [IsProbabilityMeasure ν] {is_null : γ → Prop}
    (hnull_m : MeasurableSet {g | is_null g}) {φ₀ : γ → ℝ} (hφ₀_m : Measurable φ₀)
    (hφ₀_law : ν.map φ₀ = unitIntervalMeasure) {p : γ → ℝ} (hp_m : Measurable p) {δ : ℝ}
    (hδ_nn : 0 ≤ δ) (hδ : ∀ᵐ g ∂ν, is_null g → φ₀ g ≤ p g + δ) {m' : ℕ} {q : ℝ}
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    (∫ t_vec : Fin (m' + 1) → γ, selectiveFDP (bhRejectionSet q fun j : Fin (m' + 1) ↦ p (t_vec j))
        (@Finset.filter (Fin (m' + 1)) (fun j ↦ is_null (t_vec j)) (Classical.decPred _)
          Finset.univ) ∂(Measure.pi fun _ : Fin (m' + 1) ↦ ν)) ≤ q + ((m' + 1 : ℕ) : ℝ) * δ := by
  classical
  let μ_test : Measure (Fin (m' + 1) → γ) := Measure.pi fun _ ↦ ν
  have hγ_ne : Nonempty γ := not_isEmpty_iff.mp fun h0 ↦ zero_ne_one (by
    have hu := measure_univ (μ := ν); rwa [Set.univ_eq_empty_iff.mpr h0, measure_empty] at hu)
  let g₀ : γ := Classical.choice hγ_ne
  let p_vec (t_vec : Fin (m' + 1) → γ) (j : Fin (m' + 1)) : ℝ := p (t_vec j)
  let coord (j : Fin (m' + 1)) (t_vec : Fin (m' + 1) → γ) : ℝ := if is_null (t_vec j) ∧ p (t_vec j)
    ≤ bhThreshold (Fin (m' + 1)) q (stepUpLeaveOneOutCount (bhThreshold (Fin (m' + 1)) q)
      (p_vec t_vec) j) then (stepUpLeaveOneOutCount (bhThreshold (Fin (m' + 1)) q)
        (p_vec t_vec) j : ℝ)⁻¹ else 0
  have h_decomp (t_vec : Fin (m' + 1) → γ) : selectiveFDP (bhRejectionSet q (p_vec t_vec))
      (@Finset.filter (Fin (m' + 1)) (fun j ↦ is_null (t_vec j)) (Classical.decPred _)
        Finset.univ) = ∑ j : Fin (m' + 1), coord j t_vec := by
    have hcard : (#(bhRejectionSet q (p_vec t_vec) ∩ @Finset.filter (Fin (m' + 1))
        (fun j ↦ is_null (t_vec j)) (Classical.decPred _) Finset.univ) : ℝ) = ∑ j : Fin (m' + 1),
        if is_null (t_vec j) ∧ j ∈ bhRejectionSet q (p_vec t_vec) then (1 : ℝ) else 0 := by
      rw [← sum_ite_bh_eq_card]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs <;> simp_all [Finset.mem_filter]
    rw [selectiveFDP_def, div_eq_mul_inv, hcard, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hloo := bhRejectionSet_inv_card_eq_leaveOneOut hq.1.le (p_vec t_vec) j
    by_cases hn : is_null (t_vec j)
    · simp only [coord, hn, true_and]; rw [← hloo]; split_ifs <;> ring
    · simp [coord, hn]
  have hcoord_m (j : Fin (m' + 1)) : Measurable (coord j) := by
    have hK := measurable_stepUpLeaveOneOutCount (bhThreshold (Fin (m' + 1)) q)
      (fun l ↦ hp_m.comp (measurable_pi_apply l)) j
    exact Measurable.ite ((measurable_pi_apply j hnull_m).inter (measurableSet_le
      (hp_m.comp (measurable_pi_apply j)) ((Measurable.of_discrete (f := bhThreshold
        (Fin (m' + 1)) q)).comp hK)))
      ((Measurable.of_discrete (f := fun k : ℕ ↦ (k : ℝ)⁻¹)).comp hK) measurable_const
  have hcoord_bnd (j : Fin (m' + 1)) (t_vec : Fin (m' + 1) → γ) :
      0 ≤ coord j t_vec ∧ coord j t_vec ≤ 1 := by
    dsimp only [coord]; split_ifs
    · exact ⟨by positivity, inv_le_one_of_one_le₀
        (by exact_mod_cast one_le_stepUpLeaveOneOutCount _ _ _)⟩
    · exact ⟨le_rfl, zero_le_one⟩
  have hφ₀_le1 : ∀ᵐ g ∂ν, φ₀ g ≤ 1 := ae_of_ae_map hφ₀_m.aemeasurable (hφ₀_law.symm ▸
    ((unitIntervalMeasure_def ▸ ae_restrict_mem measurableSet_Icc).mono fun _ h ↦ h.2))
  have h_bnd (j : Fin (m' + 1)) : (∫ x, coord j x ∂μ_test) ≤ q / ((m' + 1 : ℕ) : ℝ) + δ := by
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m' + 1) ↦ γ) j
    let μ_rest : Measure (Fin m' → γ) := Measure.pi fun _ ↦ ν
    have he_mp := measurePreserving_piFinSuccAbove (fun _ : Fin (m' + 1) ↦ ν) j
    let K_rest (rest : Fin m' → γ) : ℕ :=
      stepUpLeaveOneOutCount (bhThreshold (Fin (m' + 1)) q) (p_vec (e.symm (g₀, rest))) j
    let g_prod : γ × (Fin m' → γ) → ℝ := fun s ↦ if is_null s.1 ∧ p s.1 ≤
      bhThreshold (Fin (m' + 1)) q (K_rest s.2) then (K_rest s.2 : ℝ)⁻¹ else 0
    have h_comp (t_vec : Fin (m' + 1) → γ) : coord j t_vec = g_prod (e t_vec) := by
      have hK_c : stepUpLeaveOneOutCount (bhThreshold (Fin (m' + 1)) q) (p_vec t_vec) j =
          K_rest (e t_vec).2 := by
        refine stepUpLeaveOneOutCount_congr (bhThreshold (Fin (m' + 1)) q) fun l hlj ↦ ?_
        obtain ⟨l', rfl⟩ := Fin.exists_succAbove_eq hlj
        exact congrArg p (congrArg (fun p : γ × (Fin m' → γ) ↦ p.2 l')
          (e.apply_symm_apply (g₀, (e t_vec).2))).symm
      dsimp only [coord, g_prod, p_vec]; rw [hK_c]; rfl
    have hg_eq : g_prod = coord j ∘ e.symm := by
      ext s; rw [Function.comp_apply, h_comp, e.apply_symm_apply]
    have hg_int : Integrable g_prod (ν.prod μ_rest) := integrable_of_nonneg_le_one
      (hg_eq ▸ (hcoord_m j).comp e.symm.measurable) (fun s ↦ hg_eq ▸ hcoord_bnd j (e.symm s))
    have h_inner (rest : Fin m' → γ) : (∫ g, g_prod (g, rest) ∂ν) ≤ q / ((m' + 1 : ℕ) : ℝ) + δ := by
      set k := K_rest rest; have hk_ge : 1 ≤ k := one_le_stepUpLeaveOneOutCount _ _ _
      set thr := bhThreshold (Fin (m' + 1)) q k; set t_up := min 1 (thr + δ)
      have hthr_nn : 0 ≤ thr := bhThreshold_nonneg (Fin (m' + 1)) hq.1.le k
      let S_ev : Set γ := {g | is_null g} ∩ {g | p g ≤ thr}
      have hS_ev_m : MeasurableSet S_ev :=
        hnull_m.inter (measurableSet_le hp_m (measurable_const : Measurable fun _ : γ ↦ thr))
      rw [show (fun g ↦ g_prod (g, rest)) = S_ev.indicator (fun _ ↦ (k : ℝ)⁻¹) from by
        ext g; dsimp only [g_prod, S_ev]; by_cases hg : is_null g ∧ p g ≤ thr
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd hg h, indicator_of_mem hg]
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hg, indicator_of_notMem hg],
        integral_indicator_const _ hS_ev_m, smul_eq_mul]
      have h_sub : ν.real S_ev ≤ ν.real {g | φ₀ g ≤ t_up} := ENNReal.toReal_mono (measure_ne_top
        _ _) (measure_mono_ae ((hδ.and hφ₀_le1).mono fun g ⟨hg1, hg2⟩ ⟨hn, hp_le⟩ ↦ le_min hg2
        (by rw [mem_ofPred_eq] at hn hp_le; linarith [hg1 hn])))
      have h_pit : ν.real {g | φ₀ g ≤ t_up} = t_up := by
        rw [show {g | φ₀ g ≤ t_up} = φ₀ ⁻¹' Iic t_up from rfl,
          ← map_measureReal_apply hφ₀_m measurableSet_Iic, hφ₀_law, ← cdf_eq_real,
          cdf_unitIntervalMeasure, min_eq_left (min_le_left _ _),
          max_eq_right (le_min zero_le_one (by linarith))]
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_ge
      have h1_k : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge
      calc ν.real S_ev * (k : ℝ)⁻¹ ≤ t_up * (k : ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_right (h_pit ▸ h_sub) (by positivity)
        _ ≤ (thr + δ) * (k : ℝ)⁻¹ := mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
        _ = q / ((m' + 1 : ℕ) : ℝ) + δ * (k : ℝ)⁻¹ := by
          dsimp only [thr]; rw [add_mul, bhThreshold_def, Fintype.card_fin]
          congr 1; field_simp [hk_pos.ne']
        _ ≤ q / ((m' + 1 : ℕ) : ℝ) + δ := by nlinarith [inv_le_one_of_one_le₀ h1_k]
    calc (∫ t_vec, coord j t_vec ∂μ_test) = ∫ s, g_prod s ∂(ν.prod μ_rest) :=
          (integral_congr_ae (ae_of_all _ h_comp)).trans
            (he_mp.integral_comp e.measurableEmbedding g_prod)
      _ = ∫ rest, ∫ g, g_prod (g, rest) ∂ν ∂μ_rest := integral_prod_symm g_prod hg_int
      _ ≤ ∫ _rest, (q / ((m' + 1 : ℕ) : ℝ) + δ) ∂μ_rest := integral_mono_of_nonneg (ae_of_all _
          fun _ ↦ integral_nonneg fun _ ↦ by dsimp only [g_prod]; split_ifs <;> positivity)
          (integrable_const _) (ae_of_all _ h_inner)
      _ = q / ((m' + 1 : ℕ) : ℝ) + δ := by simp
  calc (∫ t_vec, selectiveFDP (bhRejectionSet q (p_vec t_vec)) (@Finset.filter (Fin (m' + 1))
          (fun j ↦ is_null (t_vec j)) (Classical.decPred _) Finset.univ) ∂μ_test)
      = ∑ j : Fin (m' + 1), ∫ t_vec, coord j t_vec ∂μ_test :=
        (integral_congr_ae (ae_of_all _ h_decomp)).trans (integral_finsetSum Finset.univ fun j _ ↦
          integrable_of_nonneg_le_one (hcoord_m j) (hcoord_bnd j))
    _ ≤ ∑ _j : Fin (m' + 1), (q / ((m' + 1 : ℕ) : ℝ) + δ) := Finset.sum_le_sum fun j _ ↦ h_bnd j
    _ = q + ((m' + 1 : ℕ) : ℝ) * δ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_add]
        have hm_ne : ((m' + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        field_simp [hm_ne]
end GenericEngine

/-! ### Section 1: Exact Asymptotic FDR and Power (Theorem A.3(ii-b)) -/
section ExactAsymptoticFDRAndPower

/-- Conditional probability form of asymptotic selective power (`appendix.tex:129, 870`). -/
theorem asympPower_cond_eq_div {𝒳 𝒴 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    [Preorder 𝒴] (hY_le : MeasurableSet {p : 𝒴 × 𝒴 | p.1 ≤ p.2}) (Q : Measure (𝒳 × 𝒴))
    (Q_XYC : Measure ((𝒳 × 𝒴) × 𝒴)) (V : 𝒳 → 𝒴 → ℝ) (q : ℝ) :
    ((Q_XYC.prod unitIntervalMeasure)[{p : ((𝒳 × 𝒴) × 𝒴) × ℝ |
        limitWeightedPValCDF Q V (V p.1.1.1 p.1.2) p.2 ≤ asympBHThreshold Q Q_XYC V q} |
      {p : ((𝒳 × 𝒴) × 𝒴) × ℝ | ¬ p.1.1.2 ≤ p.1.2}]).toReal = (Q_XYC.prod unitIntervalMeasure).real
    {p | limitWeightedPValCDF Q V (V p.1.1.1 p.1.2) p.2 ≤ asympBHThreshold Q Q_XYC V q ∧
      ¬ p.1.1.2 ≤ p.1.2} / Q_XYC.real {p | ¬ p.1.2 ≤ p.2} := by
  have hm_base : MeasurableSet {p : (𝒳 × 𝒴) × 𝒴 | ¬ p.1.2 ≤ p.2} :=
    ((measurable_snd.comp measurable_fst).prodMk measurable_snd hY_le).compl
  rw [show {p : ((𝒳 × 𝒴) × 𝒴) × ℝ | ¬ p.1.1.2 ≤ p.1.2} =
      Prod.fst ⁻¹' {p : (𝒳 × 𝒴) × 𝒴 | ¬ p.1.2 ≤ p.2} from rfl,
    ProbabilityTheory.cond_apply (measurable_fst hm_base), ENNReal.toReal_mul, ENNReal.toReal_inv,
    ← Measure.real, ← Measure.real, prod_unitInterval_real_fst Q_XYC hm_base, inv_mul_eq_div]
  congr 2; ext p; simp [and_comm]

section ExactAsymptoticTheorems
variable {𝒳 𝒴 Ω : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {P Q : Measure (𝒳 × 𝒴)} {w : 𝒳 → ℝ}
  (h : IsCovariateShift P Q w) {M : ℝ} (hM : 0 < M) (hwM : ∀ x, w x ≤ M)
  [Preorder 𝒴] (hY_le : MeasurableSet {p : 𝒴 × 𝒴 | p.1 ≤ p.2})
  {V : 𝒳 → 𝒴 → ℝ} (hV : Measurable (Function.uncurry V))
  {Q_XYC : Measure ((𝒳 × 𝒴) × 𝒴)} [IsProbabilityMeasure Q_XYC]
  {Z_cal : ℕ → Ω → 𝒳 × 𝒴} (hZ_cal : ∀ i, Measurable (Z_cal i))
  (hmap_cal : ∀ i, μ.map (Z_cal i) = P)
  (hindep_cal : Pairwise fun i j ↦ IndepFun (Z_cal i) (Z_cal j) μ)
  {Z_testC : ℕ → Ω → (𝒳 × 𝒴) × 𝒴} {U : ℕ → Ω → ℝ}
  (hZ_testC : ∀ j, Measurable (Z_testC j)) (hU : ∀ j, Measurable (U j))
  (hmap_test : ∀ j, μ.map (fun ω ↦ (Z_testC j ω, U j ω)) = Q_XYC.prod unitIntervalMeasure)
  (hindep_test : Pairwise fun j l ↦
    IndepFun (fun ω ↦ (Z_testC j ω, U j ω)) (fun ω ↦ (Z_testC l ω, U l ω)) μ)
  {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1)
  (hex : ∃ t' ∈ Set.Ioc (0 : ℝ) 1, asympBHRatio Q Q_XYC V t' < ENNReal.ofReal q)
  (hleft : ∀ ε > 0, ∃ t ∈ Set.Ioo (asympBHThreshold Q Q_XYC V q - ε)
    (asympBHThreshold Q Q_XYC V q), asympBHRatio Q Q_XYC V t < ENNReal.ofReal q)
omit [IsProbabilityMeasure μ] [Preorder 𝒴] in
private lemma hunif_rand (h : IsCovariateShift P Q w) {M : ℝ} (hM : 0 < M) (hwM : ∀ x, w x ≤ M)
    (hV : Measurable (Function.uncurry V)) (hZ_cal : ∀ i, Measurable (Z_cal i))
    (hmap_cal : ∀ i, μ.map (Z_cal i) = P)
    (hindep_cal : Pairwise fun i j ↦ IndepFun (Z_cal i) (Z_cal j) μ)
    (hZ_testC : ∀ j, Measurable (Z_testC j)) (hU : ∀ j, Measurable (U j))
    (hmap_test : ∀ j, μ.map (fun ω ↦ (Z_testC j ω, U j ω)) = Q_XYC.prod unitIntervalMeasure) :
    ∀ᵐ ω ∂μ, ∀ η > 0, ∀ᶠ n : ℕ in atTop, ∀ j : ℕ, |randWeightedConformalPVal w V
        (fun i : Fin (n + 1) ↦ Z_cal i ω) (Z_testC j ω).1.1 (Z_testC j ω).2 (U j ω) -
      limitWeightedPValCDF Q V (V (Z_testC j ω).1.1 (Z_testC j ω).2) (U j ω)| < η := by
  have hQ_prob := h.isProbabilityMeasure_right
  have hu_mem : ∀ᵐ ω ∂μ, ∀ j : ℕ, U j ω ∈ Set.Icc (0 : ℝ) 1 := ae_all_iff.mpr fun j ↦ by
    have hm : μ.map (U j) = unitIntervalMeasure := by
      rw [show U j = Prod.snd ∘ fun ω ↦ (Z_testC j ω, U j ω) from rfl, ← Measure.map_map
        measurable_snd ((hZ_testC j).prodMk (hU j)), hmap_test j, Measure.map_snd_prod,
        measure_univ, one_smul]
    exact ae_of_ae_map (hU j).aemeasurable (hm.symm ▸ (unitIntervalMeasure_def ▸
      ae_restrict_mem measurableSet_Icc))
  filter_upwards [hu_mem, tendsto_sSup_randWeightedPValFromScores_ae h hZ_cal hmap_cal hindep_cal
    hV hM] with ω hω_u hω_cal η hη
  filter_upwards [hω_cal.eventually (Metric.ball_mem_nhds 0 hη)] with n hn j
  have hbdd : BddAbove {d : ℝ | ∃ v : ℝ, ∃ u ∈ Set.Icc (0 : ℝ) 1, ∃ w₀ ∈ Set.Icc (0 : ℝ) M,
      d = |randWeightedPValFromScores (fun i : Fin (n + 1) ↦ w (Z_cal i ω).1) (fun i : Fin (n + 1)
        ↦ V (Z_cal i ω).1 (Z_cal i ω).2) w₀ v u - limitWeightedPValCDF Q V v u|} := by
    refine ⟨2, ?_⟩; rintro _ ⟨v, u, hu, w₀, hw₀, rfl⟩; exact abs_le.mpr ⟨by
      linarith [randWeightedPValFromScores_nonneg (fun i ↦ h.weight_nonneg (Z_cal i ω).1)
        (fun i : Fin (n + 1) ↦ V (Z_cal i ω).1 (Z_cal i ω).2) hw₀.1 v hu.1,
        limitWeightedPValCDF_le_one Q V hV v hu.2], by
      linarith [randWeightedPValFromScores_le_one (fun i ↦ h.weight_nonneg (Z_cal i ω).1)
        (fun i : Fin (n + 1) ↦ V (Z_cal i ω).1 (Z_cal i ω).2) hw₀.1 v hu.2,
        limitWeightedPValCDF_nonneg Q V v hu.1]⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg ((abs_nonneg _).trans (le_csSup hbdd
    ⟨0, 0, ⟨le_rfl, zero_le_one⟩, 0, ⟨le_rfl, hM.le⟩, rfl⟩))] at hn
  exact lt_of_le_of_lt (le_csSup hbdd ⟨V (Z_testC j ω).1.1 (Z_testC j ω).2, U j ω, hω_u j,
    w (Z_testC j ω).1.1, ⟨h.weight_nonneg _, hwM _⟩, rfl⟩) hn
omit [Preorder 𝒴] in
private lemma rand_hp_m (h : IsCovariateShift P Q w) (hV : Measurable (Function.uncurry V))
    (hZ_cal : ∀ i, Measurable (Z_cal i)) (hZ_testC : ∀ j, Measurable (Z_testC j))
    (hU : ∀ j, Measurable (U j)) (n j : ℕ) :
    Measurable fun ω ↦ randWeightedConformalPVal w V (fun i : Fin (n + 1) ↦ Z_cal i ω)
      (Z_testC j ω).1.1 (Z_testC j ω).2 (U j ω) :=
  (measurable_randWeightedConformalPVal_joint h.measurable_weight hV).comp
    ((measurable_pi_iff.mpr fun i : Fin (n + 1) ↦ hZ_cal i).prodMk ((hZ_testC j).prodMk (hU j)))
include h hM hwM hY_le hV hZ_cal hmap_cal hindep_cal hZ_testC hU hmap_test hindep_test hq hex hleft

/-- **Appendix A.4 Theorem A.3(ii-b) (`\label{thm:fdr_asymp_full}`, `appendix.tex:123-128`)**
(a.s. FDP limit): under `hex` and `hleft`, `selectiveFDP` converges a.s. to the asymptotic FDR. -/
theorem tendsto_joint_bh_fdp_ae : ∀ᵐ ω ∂μ, Tendsto (fun mn : ℕ × ℕ ↦ selectiveFDP
      (bhRejectionSet q fun j : Fin (mn.1 + 1) ↦ randWeightedConformalPVal w V
        (fun i : Fin (mn.2 + 1) ↦ Z_cal i ω) (Z_testC j ω).1.1 (Z_testC j ω).2 (U j ω))
      (@Finset.filter (Fin (mn.1 + 1)) (fun j ↦ (Z_testC j ω).1.2 ≤ (Z_testC j ω).2)
        (Classical.decPred _) Finset.univ)) (atTop ×ˢ atTop)
    (𝓝 (((Q_XYC.prod unitIntervalMeasure).real {p | limitWeightedPValCDF Q V (V p.1.1.1 p.1.2)
      p.2 ≤ asympBHThreshold Q Q_XYC V q ∧ p.1.1.2 ≤ p.1.2}) /
      asympPValCDF Q Q_XYC V (asympBHThreshold Q Q_XYC V q))) := by
  have hQ_prob := h.isProbabilityMeasure_right
  obtain ⟨hzero, ht_fp⟩ := asympPValLaw_singleton_threshold_eq_zero Q Q_XYC hV hq hex hleft
  have hae := tendsto_bh_fdp_ae_of_threshold (fun j ↦ (hZ_testC j).prodMk (hU j)) hmap_test
    hindep_test (measurable_asympPValFun Q hV)
    (fun n ω j ↦ randWeightedConformalPVal w V (fun i : Fin (n + 1) ↦ Z_cal i ω)
      (Z_testC j ω).1.1 (Z_testC j ω).2 (U j ω))
    (hunif_rand h hM hwM hV hZ_cal hmap_cal hindep_cal hZ_testC hU hmap_test)
    hq (asympBHThreshold_pos_lt_one Q Q_XYC V hq hex).1 (by rwa [← asympPValCDF_def])
    (tendsto_storeyBHThreshold_ae h hM hwM hV hZ_cal hmap_cal hindep_cal hZ_testC hU hmap_test
      hindep_test hq hex hleft) hzero (fun p ↦ p.1.1.2 ≤ p.1.2)
    (((measurable_snd.comp measurable_fst).prodMk measurable_snd).comp measurable_fst hY_le)
  dsimp only at hae; rwa [← asympPValCDF_def] at hae

/-- **Appendix A.4 Theorem A.3(ii-b) (`\label{thm:fdr_asymp_full}`, `appendix.tex:126-128`)**:
exact convergence of `selectiveFDR` as `(m, n) → (∞, ∞)`. -/
theorem tendsto_joint_bh_fdr : Tendsto (fun mn : ℕ × ℕ ↦ selectiveFDR μ (fun ω ↦ bhRejectionSet q
      fun j : Fin (mn.1 + 1) ↦ randWeightedConformalPVal w V
        (fun i : Fin (mn.2 + 1) ↦ Z_cal i ω) (Z_testC j ω).1.1 (Z_testC j ω).2 (U j ω))
    (fun ω ↦ @Finset.filter (Fin (mn.1 + 1)) (fun j ↦ (Z_testC j ω).1.2 ≤ (Z_testC j ω).2)
      (Classical.decPred _) Finset.univ)) (atTop ×ˢ atTop)
    (𝓝 (((Q_XYC.prod unitIntervalMeasure).real {p | limitWeightedPValCDF Q V (V p.1.1.1 p.1.2)
      p.2 ≤ asympBHThreshold Q Q_XYC V q ∧ p.1.1.2 ≤ p.1.2}) /
      asympPValCDF Q Q_XYC V (asympBHThreshold Q Q_XYC V q))) :=
  integral_bh_fdr_of_ae (fun j ↦ (hZ_testC j).prodMk (hU j))
    (fun n ω j ↦ randWeightedConformalPVal w V (fun i : Fin (n + 1) ↦ Z_cal i ω)
      (Z_testC j ω).1.1 (Z_testC j ω).2 (U j ω))
    (rand_hp_m h hV hZ_cal hZ_testC hU) hq.1.le (fun p ↦ p.1.1.2 ≤ p.1.2)
    (((measurable_snd.comp measurable_fst).prodMk measurable_snd).comp measurable_fst hY_le)
    (tendsto_joint_bh_fdp_ae h hM hwM hY_le hV hZ_cal hmap_cal hindep_cal hZ_testC hU hmap_test
      hindep_test hq hex hleft)

/-- Exact `limsup` form of Theorem A.3(ii-b) (`appendix.tex:126-128`). -/
theorem limsup_joint_bh_fdr : Filter.limsup (fun mn : ℕ × ℕ ↦ ((selectiveFDR μ
    (fun ω ↦ bhRejectionSet q fun j : Fin (mn.1 + 1) ↦ randWeightedConformalPVal w V
      (fun i : Fin (mn.2 + 1) ↦ Z_cal i ω) (Z_testC j ω).1.1 (Z_testC j ω).2 (U j ω))
    (fun ω ↦ @Finset.filter (Fin (mn.1 + 1)) (fun j ↦ (Z_testC j ω).1.2 ≤ (Z_testC j ω).2)
      (Classical.decPred _) Finset.univ) : ℝ) : EReal)) (atTop ×ˢ atTop) =
    ((((Q_XYC.prod unitIntervalMeasure).real {p | limitWeightedPValCDF Q V (V p.1.1.1 p.1.2)
      p.2 ≤ asympBHThreshold Q Q_XYC V q ∧ p.1.1.2 ≤ p.1.2}) /
      asympPValCDF Q Q_XYC V (asympBHThreshold Q Q_XYC V q) : ℝ) : EReal) :=
  (EReal.tendsto_coe.mpr (tendsto_joint_bh_fdr h hM hwM hY_le hV hZ_cal hmap_cal hindep_cal
    hZ_testC hU hmap_test hindep_test hq hex hleft)).limsup_eq

/-- **Appendix A.4 Theorem A.3(ii-b) (`\label{thm:fdr_asymp_full}`, `appendix.tex:129, 868-871`)**
(a.s. empirical power limit): exact a.s. convergence when `0 < Q_XYC.real {p | ¬ p.1.2 ≤ p.2}`. -/
theorem tendsto_joint_bh_power_ae (halt_pos : 0 < Q_XYC.real {p | ¬ p.1.2 ≤ p.2}) :
    ∀ᵐ ω ∂μ, Tendsto (fun mn : ℕ × ℕ ↦ (#(bhRejectionSet q (fun j : Fin (mn.1 + 1) ↦
          randWeightedConformalPVal w V (fun i : Fin (mn.2 + 1) ↦ Z_cal i ω)
            (Z_testC j ω).1.1 (Z_testC j ω).2 (U j ω)) ∩ @Finset.filter (Fin (mn.1 + 1))
          (fun j ↦ ¬ (Z_testC j ω).1.2 ≤ (Z_testC j ω).2) (Classical.decPred _) Finset.univ) : ℝ) /
          max (#(@Finset.filter (Fin (mn.1 + 1)) (fun j ↦ ¬ (Z_testC j ω).1.2 ≤ (Z_testC j ω).2)
            (Classical.decPred _) Finset.univ) : ℝ) 1) (atTop ×ˢ atTop)
      (𝓝 (((Q_XYC.prod unitIntervalMeasure).real
          {p | limitWeightedPValCDF Q V (V p.1.1.1 p.1.2) p.2 ≤ asympBHThreshold Q Q_XYC V q ∧
            ¬ p.1.1.2 ≤ p.1.2}) / Q_XYC.real {p | ¬ p.1.2 ≤ p.2})) := by
  have hQ_prob := h.isProbabilityMeasure_right
  obtain ⟨hzero, _⟩ := asympPValLaw_singleton_threshold_eq_zero Q Q_XYC hV hq hex hleft
  have hm_base : MeasurableSet {p : (𝒳 × 𝒴) × 𝒴 | ¬ p.1.2 ≤ p.2} :=
    ((measurable_snd.comp measurable_fst).prodMk measurable_snd hY_le).compl
  have halt_eq : (Q_XYC.prod unitIntervalMeasure).real {p | ¬ p.1.1.2 ≤ p.1.2} =
      Q_XYC.real {p | ¬ p.1.2 ≤ p.2} := prod_unitInterval_real_fst Q_XYC hm_base
  have hae := tendsto_bh_power_ae_of_threshold (fun j ↦ (hZ_testC j).prodMk (hU j)) hmap_test
    hindep_test (measurable_asympPValFun Q hV)
    (fun n ω j ↦ randWeightedConformalPVal w V (fun i : Fin (n + 1) ↦ Z_cal i ω)
      (Z_testC j ω).1.1 (Z_testC j ω).2 (U j ω))
    (hunif_rand h hM hwM hV hZ_cal hmap_cal hindep_cal hZ_testC hU hmap_test) hq
    (tendsto_storeyBHThreshold_ae h hM hwM hV hZ_cal hmap_cal hindep_cal hZ_testC hU hmap_test
      hindep_test hq hex hleft) hzero (fun p ↦ ¬ p.1.1.2 ≤ p.1.2) (measurable_fst hm_base)
    (halt_eq ▸ halt_pos)
  dsimp only at hae; rwa [halt_eq] at hae

/-- **Appendix A.4 Theorem A.3(ii-b) (`\label{thm:fdr_asymp_full}`, `appendix.tex:129, 868-871`)**:
exact convergence of `selectivePower` as `(m, n) → (∞, ∞)`. -/
theorem tendsto_joint_bh_power (halt_pos : 0 < Q_XYC.real {p | ¬ p.1.2 ≤ p.2}) :
    Tendsto (fun mn : ℕ × ℕ ↦ selectivePower μ (fun ω ↦ bhRejectionSet q fun j : Fin (mn.1 + 1) ↦
        randWeightedConformalPVal w V (fun i : Fin (mn.2 + 1) ↦ Z_cal i ω) (Z_testC j ω).1.1
          (Z_testC j ω).2 (U j ω)) (fun ω ↦ @Finset.filter (Fin (mn.1 + 1))
        (fun j ↦ ¬ (Z_testC j ω).1.2 ≤ (Z_testC j ω).2) (Classical.decPred _) Finset.univ))
      (atTop ×ˢ atTop) (𝓝 (((Q_XYC.prod unitIntervalMeasure).real {p | limitWeightedPValCDF Q V
        (V p.1.1.1 p.1.2) p.2 ≤ asympBHThreshold Q Q_XYC V q ∧ ¬ p.1.1.2 ≤ p.1.2}) /
      Q_XYC.real {p | ¬ p.1.2 ≤ p.2})) :=
  integral_bh_power_of_ae (fun j ↦ (hZ_testC j).prodMk (hU j))
    (fun n ω j ↦ randWeightedConformalPVal w V (fun i : Fin (n + 1) ↦ Z_cal i ω)
      (Z_testC j ω).1.1 (Z_testC j ω).2 (U j ω))
    (rand_hp_m h hV hZ_cal hZ_testC hU) (fun p ↦ ¬ p.1.1.2 ≤ p.1.2)
    (((measurable_snd.comp measurable_fst).prodMk measurable_snd hY_le).compl.preimage
      measurable_fst)
    (tendsto_joint_bh_power_ae h hM hwM hY_le hV hZ_cal hmap_cal hindep_cal hZ_testC hU hmap_test
      hindep_test hq hex hleft halt_pos)

/-- Exact `limsup` form of asymptotic selective power (`appendix.tex:129, 868-871`). -/
theorem limsup_joint_bh_power (halt_pos : 0 < Q_XYC.real {p | ¬ p.1.2 ≤ p.2}) :
    Filter.limsup (fun mn : ℕ × ℕ ↦ ((selectivePower μ (fun ω ↦ bhRejectionSet q
        fun j : Fin (mn.1 + 1) ↦ randWeightedConformalPVal w V (fun i : Fin (mn.2 + 1) ↦
          Z_cal i ω) (Z_testC j ω).1.1 (Z_testC j ω).2 (U j ω))
      (fun ω ↦ @Finset.filter (Fin (mn.1 + 1)) (fun j ↦ ¬ (Z_testC j ω).1.2 ≤ (Z_testC j ω).2)
        (Classical.decPred _) Finset.univ) : ℝ) : EReal)) (atTop ×ˢ atTop) =
    ((((Q_XYC.prod unitIntervalMeasure).real {p | limitWeightedPValCDF Q V (V p.1.1.1 p.1.2)
      p.2 ≤ asympBHThreshold Q Q_XYC V q ∧ ¬ p.1.1.2 ≤ p.1.2}) /
      Q_XYC.real {p | ¬ p.1.2 ≤ p.2} : ℝ) : EReal) :=
  (EReal.tendsto_coe.mpr (tendsto_joint_bh_power h hM hwM hY_le hV hZ_cal hmap_cal hindep_cal
    hZ_testC hU hmap_test hindep_test hq hex hleft halt_pos)).limsup_eq
end ExactAsymptoticTheorems
end ExactAsymptoticFDRAndPower

/-! ### Section 2: Deterministic Strict-`<` `weightedConformalPVal` Specializations -/
section DeterministicWeightedPVal

/-- Pointwise bound on `|weightedConformalPVal - randWeightedConformalPVal|`
(`sec3_method.tex:8-15`). -/
theorem weightedConformalPVal_sub_rand_abs_le {𝒳 𝒴 : Type*} {n : ℕ} {w : 𝒳 → ℝ}
    (hw_nn : ∀ x, 0 ≤ w x) (V : 𝒳 → 𝒴 → ℝ) (Z_cal : Fin n → 𝒳 × 𝒴) (X_test : 𝒳)
    (c_test : 𝒴) {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1)
    (hW : 0 < (∑ i : Fin n, w (Z_cal i).1) + w X_test) :
    |weightedConformalPVal w V Z_cal X_test c_test - randWeightedConformalPVal w V Z_cal X_test
        c_test u| ≤ (w X_test + ∑ i : Fin n, if V (Z_cal i).1 (Z_cal i).2 = V X_test c_test
        then w (Z_cal i).1 else 0) / ((∑ i : Fin n, w (Z_cal i).1) + w X_test) := by
  let S_eq := ∑ i : Fin n, if V (Z_cal i).1 (Z_cal i).2 = V X_test c_test then w (Z_cal i).1 else 0
  have hS_nn : 0 ≤ S_eq := Finset.sum_nonneg fun i _ ↦ by split_ifs; exacts [hw_nn _, le_rfl]
  rw [weightedConformalPVal_def, weightedPValFromScores_def, randWeightedConformalPVal_def,
    randWeightedPValFromScores_def, ← sub_div, show (∑ i : Fin n, if V (Z_cal i).1 (Z_cal i).2 <
      V X_test c_test then w (Z_cal i).1 else 0) + w X_test - ((∑ i : Fin n, if V (Z_cal i).1
      (Z_cal i).2 < V X_test c_test then w (Z_cal i).1 else 0) + (w X_test + S_eq) * u) =
      (1 - u) * w X_test - u * S_eq from by dsimp only [S_eq]; ring, abs_div, abs_of_pos hW]
  refine div_le_div_of_nonneg_right ((abs_sub _ _).trans ?_) hW.le
  rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hu.2), abs_of_nonneg (hw_nn _),
    abs_of_nonneg hu.1, abs_of_nonneg hS_nn]; nlinarith [hu.1, hu.2, hw_nn X_test, hS_nn]

/-- Tie-free bound `|weightedConformalPVal - randWeightedConformalPVal| ≤ w X_test / W_tot`. -/
theorem weightedConformalPVal_sub_rand_abs_le_of_ne {𝒳 𝒴 : Type*} {n : ℕ} {w : 𝒳 → ℝ}
    (hw_nn : ∀ x, 0 ≤ w x) (V : 𝒳 → 𝒴 → ℝ) (Z_cal : Fin n → 𝒳 × 𝒴) (X_test : 𝒳)
    (c_test : 𝒴) {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1)
    (hW : 0 < (∑ i : Fin n, w (Z_cal i).1) + w X_test)
    (hne : ∀ i : Fin n, V (Z_cal i).1 (Z_cal i).2 ≠ V X_test c_test) :
    |weightedConformalPVal w V Z_cal X_test c_test -
        randWeightedConformalPVal w V Z_cal X_test c_test u| ≤
      w X_test / ((∑ i : Fin n, w (Z_cal i).1) + w X_test) := by
  have h := weightedConformalPVal_sub_rand_abs_le hw_nn V Z_cal X_test c_test hu hW
  rwa [Finset.sum_eq_zero fun i _ ↦ ite_eq_right_iff.mpr fun hc ↦ absurd hc (hne i), add_zero] at h

private lemma det_pit_law {𝒳 𝒴 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    {P Q : Measure (𝒳 × 𝒴)} {w : 𝒳 → ℝ} (h : IsCovariateShift P Q w)
    {V : 𝒳 → 𝒴 → ℝ} (hV : Measurable (Function.uncurry V))
    [NullSingletonClass (Q.map (Function.uncurry V))]
    {Q_XYC : Measure ((𝒳 × 𝒴) × 𝒴)} (hQ_fst : Q_XYC.map Prod.fst = Q) :
    Measurable (fun g : (𝒳 × 𝒴) × 𝒴 ↦ cdf (Q.map (Function.uncurry V)) (V g.1.1 g.1.2)) ∧
      Q_XYC.map (fun g : (𝒳 × 𝒴) × 𝒴 ↦ cdf (Q.map (Function.uncurry V)) (V g.1.1 g.1.2)) =
        unitIntervalMeasure := by
  have := h.isProbabilityMeasure_right; let ν := Q.map (Function.uncurry V)
  have hm0 : Measurable fun z : 𝒳 × 𝒴 ↦ cdf ν (V z.1 z.2) := (monotone_cdf ν).measurable.comp hV
  refine ⟨hm0.comp measurable_fst, ?_⟩
  change Q_XYC.map ((fun z : 𝒳 × 𝒴 ↦ cdf ν (V z.1 z.2)) ∘ Prod.fst) = unitIntervalMeasure
  rw [← Measure.map_map hm0 measurable_fst, hQ_fst, ← Measure.cdf_eq_iff]; ext t
  rw [Measure.cdf_map _ _ hm0.aemeasurable t, cdf_unitIntervalMeasure, show Q.real ((fun z ↦
      cdf ν (V z.1 z.2)) ⁻¹' Iic t) = (Q.prod unitIntervalMeasure).real {p : (𝒳 × 𝒴) × ℝ |
      limitWeightedPValCDF Q V (V p.1.1 p.1.2) p.2 ≤ t} from by
    rw [show {p : (𝒳 × 𝒴) × ℝ | limitWeightedPValCDF Q V (V p.1.1 p.1.2) p.2 ≤ t} = Prod.fst ⁻¹'
      ((fun z ↦ cdf ν (V z.1 z.2)) ⁻¹' Iic t) from by ext ⟨z, u⟩; simp [ν,
      limitWeightedPValCDF_eq_cdf_of_nullSingleton Q V hV],
      prod_unitInterval_real_fst Q (hm0 measurableSet_Iic)]]
  rcases le_total t 0 with ht0 | ht0
  · rcases eq_or_lt_of_le ht0 with rfl | ht_neg
    · simpa [unitIntervalMeasure_def] using
        measureReal_limitWeightedPValCDF_le_eq Q V hV ⟨le_rfl, zero_le_one⟩
    · rw [Measure.real, measure_mono_null_ae (Eventually.of_forall fun _ hp ↦ not_le.mpr
        (lt_of_le_of_lt hp ht_neg)) (ae_iff.mp ((Measure.quasiMeasurePreserving_snd.ae
        (unitIntervalMeasure_def ▸ ae_restrict_mem measurableSet_Icc)).mono fun _ hp ↦
        limitWeightedPValCDF_nonneg Q V _ hp.1)), ENNReal.toReal_zero,
        min_eq_left (ht0.trans zero_le_one), max_eq_left ht0]
  · rcases le_total t 1 with ht1 | ht1
    · simpa [min_eq_left ht1, max_eq_right ht0, unitIntervalMeasure_def] using
        measureReal_limitWeightedPValCDF_le_eq Q V hV ⟨ht0, ht1⟩
    · rw [Measure.real, le_antisymm (prob_le_one (μ := Q.prod unitIntervalMeasure))
        (measure_univ (μ := Q.prod unitIntervalMeasure) ▸ measure_mono_ae
        ((Measure.quasiMeasurePreserving_snd.ae (unitIntervalMeasure_def ▸ ae_restrict_mem
        measurableSet_Icc)).mono fun _ hp _ ↦ (limitWeightedPValCDF_le_one Q V hV _ hp.2).trans
        ht1)), ENNReal.toReal_one, min_eq_right ht1, max_eq_right zero_le_one]
private lemma det_threshold_atom_zero {𝒳 𝒴 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    {P Q : Measure (𝒳 × 𝒴)} {w : 𝒳 → ℝ} (h : IsCovariateShift P Q w)
    {V : 𝒳 → 𝒴 → ℝ} (hV : Measurable (Function.uncurry V))
    [NullSingletonClass (Q.map (Function.uncurry V))]
    (Q_XYC : Measure ((𝒳 × 𝒴) × 𝒴)) [IsProbabilityMeasure Q_XYC]
    {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1)
    (hex : ∃ t' ∈ Set.Ioc (0 : ℝ) 1, asympBHRatio Q Q_XYC V t' < ENNReal.ofReal q)
    (hleft : ∀ ε > 0, ∃ t ∈ Set.Ioo (asympBHThreshold Q Q_XYC V q - ε)
      (asympBHThreshold Q Q_XYC V q), asympBHRatio Q Q_XYC V t < ENNReal.ofReal q) :
    let φ : (𝒳 × 𝒴) × 𝒴 → ℝ := fun p ↦ cdf (Q.map (Function.uncurry V)) (V p.1.1 p.2)
    Q_XYC.real {g | φ g = asympBHThreshold Q Q_XYC V q} = 0 ∧
      asympBHThreshold Q Q_XYC V q = q * Q_XYC.real {g | φ g ≤ asympBHThreshold Q Q_XYC V q} := by
  have := h.isProbabilityMeasure_right
  obtain ⟨hzero, ht_fp⟩ := asympPValLaw_singleton_threshold_eq_zero Q Q_XYC hV hq hex hleft
  let φ : (𝒳 × 𝒴) × 𝒴 → ℝ := fun p ↦ cdf (Q.map (Function.uncurry V)) (V p.1.1 p.2)
  have hφ_m : Measurable φ := (monotone_cdf _).measurable.comp (hV.comp ((measurable_fst.comp
    measurable_fst).prodMk measurable_snd))
  rw [show {p : ((𝒳 × 𝒴) × 𝒴) × ℝ | limitWeightedPValCDF Q V (V p.1.1.1 p.1.2) p.2 =
      asympBHThreshold Q Q_XYC V q} = Prod.fst ⁻¹' {g | φ g = asympBHThreshold Q Q_XYC V q} from by
    ext ⟨p, u⟩; simp [φ, limitWeightedPValCDF_eq_cdf_of_nullSingleton Q V hV],
    prod_unitInterval_real_fst Q_XYC (measurableSet_eq_fun hφ_m measurable_const)] at hzero
  exact ⟨hzero, by rwa [← asympPValCDF_eq_of_nullSingleton Q Q_XYC hV]⟩
private lemma hunif_det {𝒳 𝒴 Ω : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    [MeasurableSpace Ω] {μ : Measure Ω} {P Q : Measure (𝒳 × 𝒴)}
    {w : 𝒳 → ℝ} (h : IsCovariateShift P Q w) {M : ℝ} (hM : 0 < M) (hwM : ∀ x, w x ≤ M)
    {V : 𝒳 → 𝒴 → ℝ} (hV : Measurable (Function.uncurry V))
    [NullSingletonClass (Q.map (Function.uncurry V))] {Z_cal : ℕ → Ω → 𝒳 × 𝒴}
    (hZ_cal : ∀ i, Measurable (Z_cal i)) (hmap_cal : ∀ i, μ.map (Z_cal i) = P)
    (hindep_cal : Pairwise fun i j ↦ IndepFun (Z_cal i) (Z_cal j) μ)
    (Z_testC : ℕ → Ω → (𝒳 × 𝒴) × 𝒴) :
    ∀ᵐ ω ∂μ, ∀ η > 0, ∀ᶠ n : ℕ in atTop, ∀ j : ℕ, |weightedConformalPVal w V
        (fun i : Fin (n + 1) ↦ Z_cal i ω) (Z_testC j ω).1.1 (Z_testC j ω).2 -
      cdf (Q.map (Function.uncurry V)) (V (Z_testC j ω).1.1 (Z_testC j ω).2)| < η := by
  have hQ_prob := h.isProbabilityMeasure_right
  filter_upwards [tendsto_sSup_weightedPValFromScores_cdf_ae h hZ_cal hmap_cal hindep_cal hV hM]
    with ω hω_cal η hη
  filter_upwards [hω_cal.eventually (Metric.ball_mem_nhds 0 hη)] with n hn j
  have hbdd := bddAbove_weighted_err Q h.weight_nonneg V M (fun i : Fin (n + 1) ↦ Z_cal i ω)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg ((abs_nonneg _).trans
    (le_csSup hbdd ⟨0, 0, ⟨le_rfl, hM.le⟩, rfl⟩))] at hn
  exact lt_of_le_of_lt (le_csSup hbdd ⟨V (Z_testC j ω).1.1 (Z_testC j ω).2,
    w (Z_testC j ω).1.1, ⟨h.weight_nonneg _, hwM _⟩, rfl⟩) hn

section DetBH
variable {𝒳 𝒴 Ω : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {P Q : Measure (𝒳 × 𝒴)} {w : 𝒳 → ℝ}
  (h : IsCovariateShift P Q w) {M : ℝ} (hM : 0 < M) (hwM : ∀ x, w x ≤ M)
  {V : 𝒳 → 𝒴 → ℝ} (hV : Measurable (Function.uncurry V))
  [hnull_V : NullSingletonClass (Q.map (Function.uncurry V))]
  {Q_XYC : Measure ((𝒳 × 𝒴) × 𝒴)} [IsProbabilityMeasure Q_XYC]
  {Z_cal : ℕ → Ω → 𝒳 × 𝒴} (hZ_cal : ∀ i, Measurable (Z_cal i))
  (hmap_cal : ∀ i, μ.map (Z_cal i) = P)
  (hindep_cal : Pairwise fun i j ↦ IndepFun (Z_cal i) (Z_cal j) μ)
  {Z_testC : ℕ → Ω → (𝒳 × 𝒴) × 𝒴} (hZ_testC : ∀ j, Measurable (Z_testC j))
  (hmap_test : ∀ j, μ.map (Z_testC j) = Q_XYC) {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1)
include h hM hwM hV hnull_V hZ_cal hmap_cal hindep_cal hZ_testC hmap_test hq

/-- **Deterministic strict-`<` fixed-`m` Theorem 2.5(i) / A.3(i)** (`sec3_method.tex:11-15`). -/
theorem eventually_bh_weightedConformalPVal_fdr_le {m : ℕ}
    [Preorder 𝒴] (hY_le : MeasurableSet {p : 𝒴 × 𝒴 | p.1 ≤ p.2})
    (hV_mono : IsMonotoneScore V) (hQ_fst : Q_XYC.map Prod.fst = Q)
    (hindep_test : iIndepFun Z_testC μ)
    (hindep_cal_test : IndepFun (fun ω i ↦ Z_cal i ω) (fun ω j ↦ Z_testC j ω) μ) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop, selectiveFDR μ
      (fun ω ↦ bhRejectionSet q fun j : Fin m ↦ weightedConformalPVal w V
        (fun i : Fin (n + 1) ↦ Z_cal i ω) (Z_testC j ω).1.1 (Z_testC j ω).2)
      (fun ω ↦ @Finset.filter (Fin m) (fun j ↦ (Z_testC j ω).1.2 ≤ (Z_testC j ω).2)
        (Classical.decPred _) Finset.univ) ≤ q + ε := by
  classical
  cases m with
  | zero =>
    intro ε hε; refine Eventually.of_forall fun n ↦ ?_; rw [selectiveFDR_def]
    simp_rw [selectiveFDP_def, Finset.eq_empty_of_isEmpty (bhRejectionSet q _ ∩ _),
      Finset.card_empty, Nat.cast_zero, zero_div, integral_zero]; linarith [hq.1]
  | succ m' =>
    have hQ_prob := h.isProbabilityMeasure_right
    let μ_test : Measure (Fin (m' + 1) → (𝒳 × 𝒴) × 𝒴) := Measure.pi fun _ ↦ Q_XYC
    let Φ_cal (n : ℕ) (ω : Ω) : Fin (n + 1) → 𝒳 × 𝒴 := fun i ↦ Z_cal i ω
    let Φ_test (ω : Ω) : Fin (m' + 1) → (𝒳 × 𝒴) × 𝒴 := fun j ↦ Z_testC j ω
    have hΦ_cal_m (n) : Measurable (Φ_cal n) := measurable_pi_iff.mpr fun i ↦ hZ_cal i
    have hΦ_test_m : Measurable Φ_test := measurable_pi_iff.mpr fun j ↦ hZ_testC j
    have h_test_law : μ.map Φ_test = μ_test := by
      rw [(iIndepFun_iff_map_fun_eq_pi_map fun j : Fin (m' + 1) ↦
        (hZ_testC j).aemeasurable).mp (hindep_test.precomp Fin.val_injective)]
      congr 1; funext j; exact hmap_test j
    have h_ind (n) : IndepFun (Φ_cal n) Φ_test μ := hindep_cal_test.comp
      (measurable_pi_iff.mpr fun i : Fin (n + 1) ↦ measurable_pi_apply (i : ℕ))
      (measurable_pi_iff.mpr fun j : Fin (m' + 1) ↦ measurable_pi_apply (j : ℕ))
    let fdpFun (n : ℕ) (p : (Fin (n + 1) → 𝒳 × 𝒴) × (Fin (m' + 1) → (𝒳 × 𝒴) × 𝒴)) : ℝ :=
      selectiveFDP (bhRejectionSet q fun j : Fin (m' + 1) ↦ weightedConformalPVal w V p.1
        (p.2 j).1.1 (p.2 j).2) (@Finset.filter (Fin (m' + 1)) (fun j ↦ (p.2 j).1.2 ≤ (p.2 j).2)
          (Classical.decPred _) Finset.univ)
    have hfdp_m (n) : Measurable (fdpFun n) := measurable_selectiveFDP_bh hq.1.le
      (fun j ↦ (measurable_weightedConformalPVal_joint h.measurable_weight hV).comp
        (measurable_fst.prodMk ((measurable_pi_apply j).comp measurable_snd)))
      (fun j ↦ ((measurable_snd.comp measurable_fst).prodMk measurable_snd).comp
        ((measurable_pi_apply j).comp measurable_snd) hY_le)
    let G (n : ℕ) (ω : Ω) : ℝ := ∫ t_vec, fdpFun n (Φ_cal n ω, t_vec) ∂μ_test
    have hG_m (n) : Measurable (G n) :=
      ((hfdp_m n).stronglyMeasurable.integral_prod_right').measurable.comp (hΦ_cal_m n)
    have h_fdr_eq (n) : selectiveFDR μ (fun ω ↦ bhRejectionSet q fun j : Fin (m' + 1) ↦
          weightedConformalPVal w V (Φ_cal n ω) (Z_testC j ω).1.1 (Z_testC j ω).2)
        (fun ω ↦ @Finset.filter (Fin (m' + 1)) (fun j ↦ (Z_testC j ω).1.2 ≤ (Z_testC j ω).2)
          (Classical.decPred _) Finset.univ) = ∫ ω, G n ω ∂μ := by
      have hmap_j : μ.map (fun ω ↦ (Φ_cal n ω, Φ_test ω)) = (μ.map (Φ_cal n)).prod μ_test :=
        h_test_law ▸ (indepFun_iff_map_prod_eq_prod_map_map (hΦ_cal_m n).aemeasurable
          hΦ_test_m.aemeasurable).mp (h_ind n)
      have _ : IsProbabilityMeasure (μ.map (Φ_cal n)) :=
        (Measure.isProbabilityMeasure_map_iff (hΦ_cal_m n).aemeasurable).mpr inferInstance
      rw [selectiveFDR_def, show (∫ ω, fdpFun n (Φ_cal n ω, Φ_test ω) ∂μ) = ∫ p, fdpFun n p ∂
        ((μ.map (Φ_cal n)).prod μ_test) from (hmap_j ▸ integral_map
          ((hΦ_cal_m n).prodMk hΦ_test_m).aemeasurable (hfdp_m n).aestronglyMeasurable).symm,
        integral_prod (fdpFun n) (integrable_of_nonneg_le_one (hfdp_m n)
          fun _ ↦ ⟨selectiveFDP_nonneg _ _, selectiveFDP_le_one _ _⟩)]
      exact integral_map (hΦ_cal_m n).aemeasurable
        ((hfdp_m n).stronglyMeasurable.integral_prod_right').aestronglyMeasurable
    obtain ⟨hφ₀_m, hφ₀_law⟩ := det_pit_law h hV hQ_fst
    have hnull_m : MeasurableSet {g : (𝒳 × 𝒴) × 𝒴 | g.1.2 ≤ g.2} :=
      (measurable_snd.comp measurable_fst).prodMk measurable_snd hY_le
    have hex_ae : ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ max (G n ω - q) 0) atTop (𝓝 0) := by
      filter_upwards [tendsto_sSup_weightedPValFromScores_cdf_ae h hZ_cal hmap_cal hindep_cal
        hV hM] with ω hω
      let err (n : ℕ) : ℝ := sSup {d : ℝ | ∃ v : ℝ, ∃ w₀ ∈ Set.Icc (0 : ℝ) M,
        d = |weightedPValFromScores (fun i : Fin (n + 1) ↦ w (Φ_cal n ω i).1)
          (fun i : Fin (n + 1) ↦ V (Φ_cal n ω i).1 (Φ_cal n ω i).2) w₀ v -
          cdf (Q.map (Function.uncurry V)) v|}
      have herr_bdd (n) := bddAbove_weighted_err Q h.weight_nonneg V M (Φ_cal n ω)
      have herr_nn (n) : 0 ≤ err n :=
        (abs_nonneg _).trans (le_csSup (herr_bdd n) ⟨0, 0, ⟨le_rfl, hM.le⟩, rfl⟩)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa [err, Φ_cal] using hω.const_mul ((m' + 1 : ℕ) : ℝ))
        (fun _ ↦ le_max_right _ 0) fun n ↦ max_le (sub_le_iff_le_add'.mpr ?_)
          (mul_nonneg (by positivity) (herr_nn n))
      have hδ : ∀ᵐ g ∂Q_XYC, g.1.2 ≤ g.2 → cdf (Q.map (Function.uncurry V)) (V g.1.1 g.1.2) ≤
          weightedConformalPVal w V (Φ_cal n ω) g.1.1 g.2 + err n := ae_of_all _ fun g hg ↦ by
        have hc := monotone_cdf (Q.map (Function.uncurry V)) (hV_mono g.1.1 hg)
        have hd : |weightedConformalPVal w V (Φ_cal n ω) g.1.1 g.2 -
            cdf (Q.map (Function.uncurry V)) (V g.1.1 g.2)| ≤ err n :=
          le_csSup (herr_bdd n) ⟨V g.1.1 g.2, w g.1.1, ⟨h.weight_nonneg _, hwM _⟩, rfl⟩
        linarith [hc, (abs_le.mp hd).1]
      have hle := fixed_cal_bh_fdr_le_of_pit Q_XYC hnull_m hφ₀_m hφ₀_law
        ((measurable_weightedConformalPVal_joint h.measurable_weight hV).comp
          (measurable_const.prodMk measurable_id)) (herr_nn n) hδ hq (m' := m')
      change G n ω ≤ q + ((m' + 1 : ℕ) : ℝ) * err n at hle; push_cast at hle; exact hle
    let ex (n : ℕ) (ω : Ω) : ℝ := max (G n ω - q) 0
    have hex_m (n) : Measurable (ex n) := ((hG_m n).sub measurable_const).max measurable_const
    have hG_b (n ω) : 0 ≤ G n ω ∧ G n ω ≤ 1 := ⟨integral_nonneg fun _ ↦ selectiveFDP_nonneg _ _,
      (integral_mono_of_nonneg (ae_of_all _ fun _ ↦ selectiveFDP_nonneg _ _) (integrable_const 1)
        (ae_of_all _ fun _ ↦ selectiveFDP_le_one _ _)).trans_eq (by simp)⟩
    have hex_b (n ω) : 0 ≤ ex n ω ∧ ex n ω ≤ 1 :=
      ⟨le_max_right _ 0, max_le (by linarith [(hG_b n ω).2, hq.1]) zero_le_one⟩
    intro ε hε
    filter_upwards [(tendsto_integral_bounded_of_ae_tendsto hex_m hex_b hex_ae).eventually
      (Iio_mem_nhds hε)] with n hn
    have hle : (∫ ω, G n ω ∂μ) ≤ ∫ ω, (q + ex n ω) ∂μ := integral_mono
      (integrable_of_nonneg_le_one (hG_m n) (hG_b n)) ((integrable_const q).add
        (integrable_of_nonneg_le_one (hex_m n) (hex_b n))) fun ω ↦ by
      dsimp only [ex]; linarith [le_max_left (G n ω - q) 0]
    rw [integral_add (integrable_const q) (integrable_of_nonneg_le_one (hex_m n) (hex_b n)),
      integral_const, smul_eq_mul, probReal_univ, one_mul] at hle
    rw [h_fdr_eq n]; linarith [mem_Iio.mp hn]

/-- **Deterministic strict-`<` fixed-`m` `limsup` FDR bound** (`sec3_method.tex:11-15`). -/
theorem limsup_bh_weightedConformalPVal_fdr_le {m : ℕ}
    [Preorder 𝒴] (hY_le : MeasurableSet {p : 𝒴 × 𝒴 | p.1 ≤ p.2})
    (hV_mono : IsMonotoneScore V) (hQ_fst : Q_XYC.map Prod.fst = Q)
    (hindep_test : iIndepFun Z_testC μ)
    (hindep_cal_test : IndepFun (fun ω i ↦ Z_cal i ω) (fun ω j ↦ Z_testC j ω) μ) :
    Filter.limsup (fun n : ℕ ↦ ((selectiveFDR μ
        (fun ω ↦ bhRejectionSet q fun j : Fin m ↦ weightedConformalPVal w V
          (fun i : Fin (n + 1) ↦ Z_cal i ω) (Z_testC j ω).1.1 (Z_testC j ω).2)
        (fun ω ↦ @Finset.filter (Fin m) (fun j ↦ (Z_testC j ω).1.2 ≤ (Z_testC j ω).2)
          (Classical.decPred _) Finset.univ) : ℝ) : EReal)) atTop ≤ (q : EReal) :=
  limsup_ereal_le_of_eventually_le (eventually_bh_weightedConformalPVal_fdr_le h hM hwM hV hZ_cal
    hmap_cal hindep_cal hZ_testC hmap_test hq hY_le hV_mono hQ_fst hindep_test hindep_cal_test)

section DetExact
variable (hindep_test : Pairwise fun j l ↦ IndepFun (Z_testC j) (Z_testC l) μ)
  (hex : ∃ t' ∈ Set.Ioc (0 : ℝ) 1, asympBHRatio Q Q_XYC V t' < ENNReal.ofReal q)
  (hleft : ∀ ε > 0, ∃ t ∈ Set.Ioo (asympBHThreshold Q Q_XYC V q - ε)
    (asympBHThreshold Q Q_XYC V q), asympBHRatio Q Q_XYC V t < ENNReal.ofReal q)
include hindep_test hex hleft

/-- Almost-sure convergence of the Storey BH threshold for deterministic `weightedConformalPVal`
under `[NullSingletonClass (Q.map (Function.uncurry V))]`. -/
theorem tendsto_storeyBHThreshold_weightedConformalPVal_ae : ∀ᵐ ω ∂μ, Tendsto (fun mn : ℕ × ℕ ↦
      storeyBHThreshold q (fun j : Fin (mn.1 + 1) ↦ weightedConformalPVal w V
        (fun i : Fin (mn.2 + 1) ↦ Z_cal i ω) (Z_testC j ω).1.1 (Z_testC j ω).2))
    (atTop ×ˢ atTop) (𝓝 (asympBHThreshold Q Q_XYC V q)) := by
  have hQ_prob := h.isProbabilityMeasure_right; set t_star := asympBHThreshold Q Q_XYC V q
  obtain ⟨ht_pos, ht_lt1⟩ := asympBHThreshold_pos_lt_one Q Q_XYC V hq hex
  let φ : (𝒳 × 𝒴) × 𝒴 → ℝ := fun p ↦ cdf (Q.map (Function.uncurry V)) (V p.1.1 p.2)
  have hφ_m : Measurable φ := (monotone_cdf _).measurable.comp (hV.comp ((measurable_fst.comp
    measurable_fst).prodMk measurable_snd))
  have hcdf_eq (t : ℝ) : asympPValCDF Q Q_XYC V t = cdf (Q_XYC.map φ) t := by
    rw [asympPValCDF_eq_of_nullSingleton Q Q_XYC hV t, Measure.cdf_map _ _ hφ_m.aemeasurable t]; rfl
  refine tendsto_storeyBHThreshold_of_unif hZ_testC hmap_test hindep_test hφ_m
    (fun n ω j ↦ weightedConformalPVal w V (fun i : Fin (n + 1) ↦ Z_cal i ω)
      (Z_testC j ω).1.1 (Z_testC j ω).2)
    (hunif_det h hM hwM hV hZ_cal hmap_cal hindep_cal Z_testC) hq ht_pos ht_lt1 ?_ ?_
  · dsimp only [t_star]; rw [asympBHThreshold_eq_sSup_le_mul Q Q_XYC V hq.1.le]; simp_rw [hcdf_eq]
  · intro ε hε
    obtain ⟨t, ht_Ioo, ht_lt⟩ := hleft (min ε (t_star / 2)) (lt_min hε (half_pos ht_pos))
    have ht_p : 0 < t := by linarith [ht_Ioo.1, min_le_right ε (t_star / 2)]
    exact ⟨t, ⟨lt_of_le_of_lt (sub_le_sub_left (min_le_left _ _) t_star) ht_Ioo.1, ht_Ioo.2⟩,
      hcdf_eq t ▸ (asympBHRatio_lt_iff Q Q_XYC V hq.1 ht_p).mp ht_lt⟩

/-- **Deterministic strict-`<` Theorem A.3(ii-b) exact asymptotic FDR**
(`sec3_method.tex:11-15`). -/
theorem tendsto_joint_bh_weightedConformalPVal_fdr
    [Preorder 𝒴] (hY_le : MeasurableSet {p : 𝒴 × 𝒴 | p.1 ≤ p.2}) :
    Tendsto (fun mn : ℕ × ℕ ↦ selectiveFDR μ (fun ω ↦ bhRejectionSet q fun j : Fin (mn.1 + 1) ↦
        weightedConformalPVal w V (fun i : Fin (mn.2 + 1) ↦ Z_cal i ω) (Z_testC j ω).1.1
          (Z_testC j ω).2) (fun ω ↦ @Finset.filter (Fin (mn.1 + 1))
        (fun j ↦ (Z_testC j ω).1.2 ≤ (Z_testC j ω).2) (Classical.decPred _) Finset.univ))
      (atTop ×ˢ atTop) (𝓝 (Q_XYC.real {p | cdf (Q.map (Function.uncurry V)) (V p.1.1 p.2) ≤
        asympBHThreshold Q Q_XYC V q ∧ p.1.2 ≤ p.2} /
      asympPValCDF Q Q_XYC V (asympBHThreshold Q Q_XYC V q))) := by
  have hQ_prob := h.isProbabilityMeasure_right
  obtain ⟨hzero', ht_fp'⟩ := det_threshold_atom_zero h hV Q_XYC hq hex hleft
  let φ : (𝒳 × 𝒴) × 𝒴 → ℝ := fun p ↦ cdf (Q.map (Function.uncurry V)) (V p.1.1 p.2)
  have hφ_m : Measurable φ := (monotone_cdf _).measurable.comp (hV.comp ((measurable_fst.comp
    measurable_fst).prodMk measurable_snd))
  have hlim := integral_bh_fdr_of_ae hZ_testC
    (fun n ω j ↦ weightedConformalPVal w V (fun i : Fin (n + 1) ↦ Z_cal i ω)
      (Z_testC j ω).1.1 (Z_testC j ω).2)
    (fun n j ↦ (measurable_weightedConformalPVal_joint h.measurable_weight hV).comp
      ((measurable_pi_iff.mpr fun i : Fin (n + 1) ↦ hZ_cal i).prodMk (hZ_testC j)))
    hq.1.le (fun p ↦ p.1.2 ≤ p.2) ((measurable_snd.comp measurable_fst).prodMk measurable_snd hY_le)
    (tendsto_bh_fdp_ae_of_threshold hZ_testC hmap_test hindep_test hφ_m
      (fun n ω j ↦ weightedConformalPVal w V (fun i : Fin (n + 1) ↦ Z_cal i ω)
        (Z_testC j ω).1.1 (Z_testC j ω).2)
      (hunif_det h hM hwM hV hZ_cal hmap_cal hindep_cal Z_testC) hq
      (asympBHThreshold_pos_lt_one Q Q_XYC V hq hex).1 ht_fp'
      (tendsto_storeyBHThreshold_weightedConformalPVal_ae h hM hwM hV hZ_cal hmap_cal hindep_cal
        hZ_testC hmap_test hq hindep_test hex hleft) hzero' (fun p ↦ p.1.2 ≤ p.2)
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd hY_le))
  rwa [← asympPValCDF_eq_of_nullSingleton Q Q_XYC hV] at hlim

/-- Exact `limsup` FDR form for deterministic `weightedConformalPVal`. -/
theorem limsup_joint_bh_weightedConformalPVal_fdr
    [Preorder 𝒴] (hY_le : MeasurableSet {p : 𝒴 × 𝒴 | p.1 ≤ p.2}) :
    Filter.limsup (fun mn : ℕ × ℕ ↦ ((selectiveFDR μ (fun ω ↦ bhRejectionSet q
        fun j : Fin (mn.1 + 1) ↦ weightedConformalPVal w V (fun i : Fin (mn.2 + 1) ↦ Z_cal i ω)
          (Z_testC j ω).1.1 (Z_testC j ω).2) (fun ω ↦ @Finset.filter (Fin (mn.1 + 1))
        (fun j ↦ (Z_testC j ω).1.2 ≤ (Z_testC j ω).2) (Classical.decPred _) Finset.univ) : ℝ) :
      EReal)) (atTop ×ˢ atTop) = ((Q_XYC.real {p | cdf (Q.map (Function.uncurry V)) (V p.1.1 p.2)
        ≤ asympBHThreshold Q Q_XYC V q ∧ p.1.2 ≤ p.2} /
      asympPValCDF Q Q_XYC V (asympBHThreshold Q Q_XYC V q) : ℝ) : EReal) :=
  (EReal.tendsto_coe.mpr (tendsto_joint_bh_weightedConformalPVal_fdr h hM hwM hV hZ_cal hmap_cal
    hindep_cal hZ_testC hmap_test hq hindep_test hex hleft hY_le)).limsup_eq

/-- **Deterministic strict-`<` Theorem A.3(ii-b) exact asymptotic power**
(`sec3_method.tex:11-15`). -/
theorem tendsto_joint_bh_weightedConformalPVal_power
    [Preorder 𝒴] (hY_le : MeasurableSet {p : 𝒴 × 𝒴 | p.1 ≤ p.2})
    (halt_pos : 0 < Q_XYC.real {p | ¬ p.1.2 ≤ p.2}) :
    Tendsto (fun mn : ℕ × ℕ ↦ selectivePower μ (fun ω ↦ bhRejectionSet q fun j : Fin (mn.1 + 1) ↦
        weightedConformalPVal w V (fun i : Fin (mn.2 + 1) ↦ Z_cal i ω) (Z_testC j ω).1.1
          (Z_testC j ω).2) (fun ω ↦ @Finset.filter (Fin (mn.1 + 1))
        (fun j ↦ ¬ (Z_testC j ω).1.2 ≤ (Z_testC j ω).2) (Classical.decPred _) Finset.univ))
      (atTop ×ˢ atTop) (𝓝 (Q_XYC.real {p | cdf (Q.map (Function.uncurry V)) (V p.1.1 p.2) ≤
        asympBHThreshold Q Q_XYC V q ∧ ¬ p.1.2 ≤ p.2} / Q_XYC.real {p | ¬ p.1.2 ≤ p.2})) := by
  have hQ_prob := h.isProbabilityMeasure_right
  obtain ⟨hzero', _⟩ := det_threshold_atom_zero h hV Q_XYC hq hex hleft
  let φ : (𝒳 × 𝒴) × 𝒴 → ℝ := fun p ↦ cdf (Q.map (Function.uncurry V)) (V p.1.1 p.2)
  have hφ_m : Measurable φ := (monotone_cdf _).measurable.comp (hV.comp ((measurable_fst.comp
    measurable_fst).prodMk measurable_snd))
  have halt_m : MeasurableSet {p : (𝒳 × 𝒴) × 𝒴 | ¬ p.1.2 ≤ p.2} :=
    ((measurable_snd.comp measurable_fst).prodMk measurable_snd hY_le).compl
  exact integral_bh_power_of_ae hZ_testC
    (fun n ω j ↦ weightedConformalPVal w V (fun i : Fin (n + 1) ↦ Z_cal i ω)
      (Z_testC j ω).1.1 (Z_testC j ω).2)
    (fun n j ↦ (measurable_weightedConformalPVal_joint h.measurable_weight hV).comp
      ((measurable_pi_iff.mpr fun i : Fin (n + 1) ↦ hZ_cal i).prodMk (hZ_testC j)))
    (fun p ↦ ¬ p.1.2 ≤ p.2) halt_m (tendsto_bh_power_ae_of_threshold hZ_testC hmap_test hindep_test
      hφ_m (fun n ω j ↦ weightedConformalPVal w V (fun i : Fin (n + 1) ↦ Z_cal i ω)
        (Z_testC j ω).1.1 (Z_testC j ω).2)
      (hunif_det h hM hwM hV hZ_cal hmap_cal hindep_cal Z_testC) hq
      (tendsto_storeyBHThreshold_weightedConformalPVal_ae h hM hwM hV hZ_cal hmap_cal hindep_cal
        hZ_testC hmap_test hq hindep_test hex hleft) hzero' (fun p ↦ ¬ p.1.2 ≤ p.2) halt_m
      halt_pos)

/-- Exact `limsup` power form for deterministic `weightedConformalPVal`. -/
theorem limsup_joint_bh_weightedConformalPVal_power
    [Preorder 𝒴] (hY_le : MeasurableSet {p : 𝒴 × 𝒴 | p.1 ≤ p.2})
    (halt_pos : 0 < Q_XYC.real {p | ¬ p.1.2 ≤ p.2}) :
    Filter.limsup (fun mn : ℕ × ℕ ↦ ((selectivePower μ (fun ω ↦ bhRejectionSet q
        fun j : Fin (mn.1 + 1) ↦ weightedConformalPVal w V (fun i : Fin (mn.2 + 1) ↦ Z_cal i ω)
          (Z_testC j ω).1.1 (Z_testC j ω).2) (fun ω ↦ @Finset.filter (Fin (mn.1 + 1))
        (fun j ↦ ¬ (Z_testC j ω).1.2 ≤ (Z_testC j ω).2) (Classical.decPred _) Finset.univ) : ℝ) :
      EReal)) (atTop ×ˢ atTop) = ((Q_XYC.real {p | cdf (Q.map (Function.uncurry V)) (V p.1.1 p.2)
        ≤ asympBHThreshold Q Q_XYC V q ∧ ¬ p.1.2 ≤ p.2} / Q_XYC.real {p | ¬ p.1.2 ≤ p.2} : ℝ) :
      EReal) :=
  (EReal.tendsto_coe.mpr (tendsto_joint_bh_weightedConformalPVal_power h hM hwM hV hZ_cal hmap_cal
    hindep_cal hZ_testC hmap_test hq hindep_test hex hleft hY_le halt_pos)).limsup_eq
end DetExact
end DetBH
end DeterministicWeightedPVal

end Papers.arxiv_2307_09291
