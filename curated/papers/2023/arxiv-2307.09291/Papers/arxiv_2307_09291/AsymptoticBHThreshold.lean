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

public import Papers.arxiv_2307_09291.AsymptoticBHBase

import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.StrongLaw

/-!
# Asymptotic BH FDR Control and Storey Threshold Convergence

Formalization of Section 2.3 Theorem 2.5(i)--(ii-a) (`\label{thm:fdr_asymp}`,
`sec2_pval.tex:124-162`), Appendix A.4 Theorem A.3(i)--(ii-a) (`\label{thm:fdr_asymp_full}`,
`appendix.tex:94-126`), and the Appendix B.4 Storey threshold limit analysis
(`appendix.tex:787-850`) of Jin and Candès (`arXiv:2307.09291v1`), formalized under standard Lean
axioms without any extra atomlessness (`NullSingletonClass`) hypothesis:

1. **Fixed-`m` asymptotic FDR control (`eventually_bh_randWeightedConformalPVal_fdr_le`,
   `limsup_bh_randWeightedConformalPVal_fdr_le`)**: Theorem 2.5(i) and Theorem A.3(i) via
   conditional-on-calibration Benjamini--Hochberg leave-one-out decomposition and uniform
   calibration score convergence.
2. **Asymptotic BH ratio, threshold, selective power, and joint `(m, n) → (∞, ∞)` FDR upper bound
   (`asympBHRatio`, `asympBHThreshold`, `selectivePower`,
   `eventually_joint_bh_randWeightedConformalPVal_fdr_le`,
   `limsup_joint_bh_randWeightedConformalPVal_fdr_le`)**: Theorem 2.5(ii) and Theorem A.3(ii-a).
3. **Threshold continuity and Storey BH threshold convergence
   (`asympPValLaw_singleton_threshold_eq_zero`, `tendsto_storeyBHThreshold_ae`)**: exact fixed-point
   identity `t^* = q * asympPValCDF Q Q_XYC V t^*`, zero point mass at `t^*`, and almost-sure
   convergence `storeyBHThreshold q (pVec mn ω) → t^*` as `(m, n) → (∞, ∞)`.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set Statistics
open scoped ENNReal Finset Topology

namespace Papers.arxiv_2307_09291

/-! ### Internal measurability, calibration-error, and strong-law helpers -/

section InternalHelpers

private lemma integral_finset_sum_real {α ι : Type*} [MeasurableSpace α] (s : Finset ι)
    {μ : Measure α} {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ x, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  suffices h : Integrable (fun x ↦ ∑ i ∈ s, f i x) μ ∧
      (∫ x, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ from h.2
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    obtain ⟨hint_s, hint_eq⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have ha_int := hf a (Finset.mem_insert_self a s)
    simp_rw [Finset.sum_insert ha]
    exact ⟨ha_int.add hint_s, by rw [integral_add ha_int hint_s, hint_eq]⟩

private lemma measurable_selectiveFDP_bh {α : Type*} [MeasurableSpace α] {m : ℕ}
    {q : ℝ} (hq : 0 ≤ q) {p : α → Fin m → ℝ} (hp : ∀ j : Fin m, Measurable fun x ↦ p x j)
    {P : Fin m → α → Prop} (hP : ∀ j : Fin m, MeasurableSet {x : α | P j x}) :
    Measurable fun x : α ↦ selectiveFDP (bhRejectionSet q (p x))
      (@Finset.filter (Fin m) (fun j ↦ P j x) (Classical.decPred _) Finset.univ) := by
  classical
  have h_cnt : Measurable fun x : α ↦ stepUpCount (bhThreshold (Fin m) q) (p x) :=
    measurable_stepUpCount (bhThreshold (Fin m) q) hp
  have h_thr : Measurable fun x : α ↦
      bhThreshold (Fin m) q (stepUpCount (bhThreshold (Fin m) q) (p x)) :=
    (Measurable.of_discrete (f := bhThreshold (Fin m) q)).comp h_cnt
  have h_ind (j : Fin m) : Measurable fun x : α ↦
      if j ∈ bhRejectionSet q (p x) ∧ P j x then (1 : ℝ) else 0 := by
    have h_iff (x : α) : (j ∈ bhRejectionSet q (p x) ∧ P j x) ↔
        (0 < stepUpCount (bhThreshold (Fin m) q) (p x) ∧
          p x j ≤ bhThreshold (Fin m) q (stepUpCount (bhThreshold (Fin m) q) (p x))) ∧ P j x := by
      rw [bhRejectionSet_def, mem_stepUpSet_iff]
    simp_rw [h_iff]
    exact Measurable.ite (((measurableSet_lt measurable_const h_cnt).inter
      (measurableSet_le (hp j) h_thr)).inter (hP j))
      (measurable_const : Measurable fun _ : α ↦ (1 : ℝ))
      (measurable_const : Measurable fun _ : α ↦ (0 : ℝ))
  have h_den : Measurable fun x : α ↦ max (#(bhRejectionSet q (p x)) : ℝ) 1 := by
    have h_card (x : α) : #(bhRejectionSet q (p x)) =
        stepUpCount (bhThreshold (Fin m) q) (p x) := by
      rw [card_bhRejectionSet hq (p x), bhCount_def]
    simp_rw [h_card]
    exact (Measurable.of_discrete (f := fun k : ℕ ↦ max (k : ℝ) 1)).comp h_cnt
  have h_eq : (fun x : α ↦ selectiveFDP (bhRejectionSet q (p x))
        (@Finset.filter (Fin m) (fun j ↦ P j x) (Classical.decPred _) Finset.univ)) =
      fun x ↦ (∑ j : Fin m, if j ∈ bhRejectionSet q (p x) ∧ P j x then (1 : ℝ) else 0) /
        max (#(bhRejectionSet q (p x)) : ℝ) 1 := by
    ext x; rw [selectiveFDP_def]; congr 1
    rw [Finset.sum_boole]; congr 1
    refine Finset.card_bij (fun j _ ↦ j) (fun _ hj ↦ by simpa using hj)
      (fun _ _ _ _ h ↦ h) (fun j hj ↦ ⟨j, by simpa using hj, rfl⟩)
  rw [h_eq]
  exact (Finset.measurable_fun_sum Finset.univ fun j _ ↦ h_ind j).div h_den

private lemma measurable_randWeightedConformalPVal_joint {𝒳 𝒴 : Type*}
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] {n : ℕ}
    {w : 𝒳 → ℝ} (hw : Measurable w)
    {V : 𝒳 → 𝒴 → ℝ} (hV : Measurable (Function.uncurry V)) :
    Measurable fun p : (Fin (n + 1) → 𝒳 × 𝒴) × (((𝒳 × 𝒴) × 𝒴) × ℝ) ↦
      randWeightedConformalPVal w V p.1 p.2.1.1.1 p.2.1.2 p.2.2 := by
  let α := (Fin (n + 1) → 𝒳 × 𝒴) × (((𝒳 × 𝒴) × 𝒴) × ℝ)
  have hw_i (i : Fin (n + 1)) : Measurable fun p : α ↦ w (p.1 i).1 :=
    hw.comp (measurable_fst.comp ((measurable_pi_apply i).comp measurable_fst))
  have hV_i (i : Fin (n + 1)) : Measurable fun p : α ↦ V (p.1 i).1 (p.1 i).2 :=
    hV.comp ((measurable_pi_apply i).comp measurable_fst)
  have hw_t : Measurable fun p : α ↦ w p.2.1.1.1 :=
    hw.comp (measurable_fst.comp (measurable_fst.comp (measurable_fst.comp measurable_snd)))
  have hV_t : Measurable fun p : α ↦ V p.2.1.1.1 p.2.1.2 :=
    hV.comp ((measurable_fst.comp (measurable_fst.comp (measurable_fst.comp measurable_snd))).prodMk
      (measurable_snd.comp (measurable_fst.comp measurable_snd)))
  have hu_t : Measurable fun p : α ↦ p.2.2 := measurable_snd.comp measurable_snd
  have h_eq : (fun p : α ↦ randWeightedConformalPVal w V p.1 p.2.1.1.1 p.2.1.2 p.2.2) =
      fun p ↦ ((∑ i : Fin (n + 1),
            {q : α | V (q.1 i).1 (q.1 i).2 < V q.2.1.1.1 q.2.1.2}.indicator
              (fun q ↦ w (q.1 i).1) p) +
          p.2.2 * (w p.2.1.1.1 + ∑ i : Fin (n + 1),
            {q : α | V (q.1 i).1 (q.1 i).2 = V q.2.1.1.1 q.2.1.2}.indicator
              (fun q ↦ w (q.1 i).1) p)) /
        ((∑ i : Fin (n + 1), w (p.1 i).1) + w p.2.1.1.1) := by
    ext p; rw [randWeightedConformalPVal_def, randWeightedPValFromScores_def]
    simp only [Set.indicator_apply, Set.mem_ofPred_eq]; ring
  rw [h_eq]
  have hnum1 := Finset.measurable_fun_sum Finset.univ fun i _ ↦
    (hw_i i).indicator (measurableSet_lt (hV_i i) hV_t)
  have hnum2 := Finset.measurable_fun_sum Finset.univ fun i _ ↦
    (hw_i i).indicator (measurableSet_eq_fun (hV_i i) hV_t)
  have hden := (Finset.measurable_fun_sum Finset.univ fun i _ ↦ hw_i i).add hw_t
  exact (hnum1.add (hu_t.mul (hw_t.add hnum2))).div hden

private lemma bddAbove_cal_pval_err {𝒳 𝒴 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    (Q : Measure (𝒳 × 𝒴)) [IsProbabilityMeasure Q]
    {w : 𝒳 → ℝ} (hw_nn : ∀ x, 0 ≤ w x) {V : 𝒳 → 𝒴 → ℝ} (hV : Measurable (Function.uncurry V))
    (M : ℝ) {n : ℕ} (z_cal : Fin (n + 1) → 𝒳 × 𝒴) :
    BddAbove {d : ℝ | ∃ v : ℝ, ∃ u ∈ Set.Icc (0 : ℝ) 1, ∃ w₀ ∈ Set.Icc (0 : ℝ) M,
      d = |randWeightedPValFromScores (fun i : Fin (n + 1) ↦ w (z_cal i).1)
        (fun i : Fin (n + 1) ↦ V (z_cal i).1 (z_cal i).2) w₀ v u -
        limitWeightedPValCDF Q V v u|} := by
  refine ⟨2, ?_⟩
  rintro _ ⟨v, u, hu, w₀, hw₀, rfl⟩
  refine abs_le.mpr ⟨?_, ?_⟩
  · linarith [randWeightedPValFromScores_nonneg (fun i ↦ hw_nn (z_cal i).1)
      (fun i : Fin (n + 1) ↦ V (z_cal i).1 (z_cal i).2) hw₀.1 v hu.1,
      limitWeightedPValCDF_le_one Q V hV v hu.2]
  · linarith [randWeightedPValFromScores_le_one (fun i ↦ hw_nn (z_cal i).1)
      (fun i : Fin (n + 1) ↦ V (z_cal i).1 (z_cal i).2) hw₀.1 v hu.2,
      limitWeightedPValCDF_nonneg Q V v hu.1]

private lemma cal_pval_err_nonneg {𝒳 𝒴 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    (Q : Measure (𝒳 × 𝒴)) [IsProbabilityMeasure Q]
    {w : 𝒳 → ℝ} (hw_nn : ∀ x, 0 ≤ w x) {V : 𝒳 → 𝒴 → ℝ} (hV : Measurable (Function.uncurry V))
    {M : ℝ} (hM : 0 < M) {n : ℕ} (z_cal : Fin (n + 1) → 𝒳 × 𝒴) :
    0 ≤ sSup {d : ℝ | ∃ v : ℝ, ∃ u ∈ Set.Icc (0 : ℝ) 1, ∃ w₀ ∈ Set.Icc (0 : ℝ) M,
      d = |randWeightedPValFromScores (fun i : Fin (n + 1) ↦ w (z_cal i).1)
        (fun i : Fin (n + 1) ↦ V (z_cal i).1 (z_cal i).2) w₀ v u -
        limitWeightedPValCDF Q V v u|} :=
  (abs_nonneg _).trans (le_csSup (bddAbove_cal_pval_err Q hw_nn hV M z_cal)
    ⟨0, 0, ⟨le_rfl, zero_le_one⟩, 0, ⟨le_rfl, hM.le⟩, rfl⟩)

private lemma bddAbove_empiricalCdf_err (x : ℕ → ℝ) (m : ℕ) (ν : Measure ℝ) :
    BddAbove (Set.range fun s : ℝ ↦ |empiricalCdf x m s - cdf ν s|) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨s, rfl⟩
  rw [empiricalCdf_eq_empiricalCdfOfFintype]
  exact abs_le.mpr ⟨by
    linarith [empiricalCdfOfFintype_nonneg (fun j : Fin (m + 1) ↦ x j) s, cdf_le_one ν s], by
    linarith [empiricalCdfOfFintype_le_one (fun j : Fin (m + 1) ↦ x j) s, cdf_nonneg ν s]⟩

private lemma ae_all_mem_Icc_of_map_prod_unitInterval {Ω α : Type*}
    [MeasurableSpace Ω] [MeasurableSpace α] {μ : Measure Ω} {ν : Measure α}
    [IsProbabilityMeasure ν] {Z : ℕ → Ω → α} {U : ℕ → Ω → ℝ}
    (hZ : ∀ j, Measurable (Z j)) (hU : ∀ j, Measurable (U j))
    (hmap : ∀ j, μ.map (fun ω ↦ (Z j ω, U j ω)) = ν.prod unitIntervalMeasure) :
    ∀ᵐ ω ∂μ, ∀ j : ℕ, U j ω ∈ Set.Icc (0 : ℝ) 1 := by
  rw [ae_all_iff]
  intro j
  have hmap_u : μ.map (U j) = unitIntervalMeasure := by
    have h1 : U j = Prod.snd ∘ fun ω ↦ (Z j ω, U j ω) := rfl
    rw [h1, ← Measure.map_map measurable_snd ((hZ j).prodMk (hU j)), hmap j,
      Measure.map_snd_prod, measure_univ, one_smul]
  have hae_u : ∀ᵐ u ∂unitIntervalMeasure, u ∈ Set.Icc (0 : ℝ) 1 := by
    rw [unitIntervalMeasure_def]; exact ae_restrict_mem measurableSet_Icc
  exact ae_of_ae_map (hU j).aemeasurable (hmap_u.symm ▸ hae_u)

private lemma eventually_integral_le_of_ae_tendsto_max_sub {ι Ω : Type*} [MeasurableSpace Ω]
    {l : Filter ι} [l.IsCountablyGenerated] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : ι → Ω → ℝ} {q : ℝ} (hq : 0 < q) (hf_meas : ∀ i, Measurable (f i))
    (hf_nn : ∀ i ω, 0 ≤ f i ω) (hf_le1 : ∀ i ω, f i ω ≤ 1)
    (hae : ∀ᵐ ω ∂μ, Tendsto (fun i ↦ max (f i ω - q) 0) l (𝓝 0)) :
    ∀ ε > 0, ∀ᶠ i in l, (∫ ω, f i ω ∂μ) ≤ q + ε := by
  let excess (i : ι) (ω : Ω) : ℝ := max (f i ω - q) 0
  have hex_meas (i : ι) : Measurable (excess i) :=
    ((hf_meas i).sub measurable_const).max measurable_const
  have hex_int_tendsto : Tendsto (fun i : ι ↦ ∫ ω, excess i ω ∂μ) l (𝓝 0) := by
    rw [← integral_zero Ω ℝ (μ := μ)]
    exact tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (Eventually.of_forall fun i ↦ (hex_meas i).aestronglyMeasurable)
      (Eventually.of_forall fun i ↦ ae_of_all μ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ 0)]
        exact max_le (by linarith [hf_le1 i ω]) zero_le_one)
      (integrable_const 1) hae
  intro ε hε
  filter_upwards [hex_int_tendsto.eventually (Iio_mem_nhds hε)] with i hi
  have hf_int : Integrable (f i) μ :=
    Integrable.mono' (integrable_const 1) (hf_meas i).aestronglyMeasurable
      (ae_of_all μ fun ω ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (hf_nn i ω)]; exact hf_le1 i ω)
  have hex_int : Integrable (excess i) μ :=
    Integrable.mono' (integrable_const 1) (hex_meas i).aestronglyMeasurable
      (ae_of_all μ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ 0)]
        exact max_le (by linarith [hf_le1 i ω]) zero_le_one)
  have h_le : (∫ ω, f i ω ∂μ) ≤ q + ∫ ω, excess i ω ∂μ := by
    calc
      (∫ ω, f i ω ∂μ) ≤ ∫ ω, (q + excess i ω) ∂μ :=
        integral_mono hf_int ((integrable_const q).add hex_int) fun ω ↦ by
          dsimp only [excess]; linarith [le_max_left (f i ω - q) 0]
      _ = (∫ _ω, q ∂μ) + ∫ ω, excess i ω ∂μ := integral_add (integrable_const q) hex_int
      _ = q + ∫ ω, excess i ω ∂μ := by simp
  linarith [mem_Iio.mp hi]

private lemma limsup_ereal_le_of_eventually_le {ι : Type*} {l : Filter ι}
    {f : ι → ℝ} {q : ℝ} (hev : ∀ ε > 0, ∀ᶠ i in l, f i ≤ q + ε) :
    Filter.limsup (fun i ↦ (f i : EReal)) l ≤ (q : EReal) := by
  rw [Filter.limsup_le_iff]
  intro y hy
  rcases eq_top_or_lt_top y with rfl | hy_top
  · exact Eventually.of_forall fun i ↦ EReal.coe_lt_top (f i)
  · lift y to ℝ using ⟨hy_top.ne, (lt_of_le_of_lt (EReal.bot_lt_coe q).le hy).ne'⟩
    have hq_lt_y : q < y := EReal.coe_lt_coe_iff.mp hy
    filter_upwards [hev ((y - q) / 2) (by linarith)] with i hi
    exact EReal.coe_lt_coe_iff.mpr (by linarith)

private lemma tendsto_avg_indicator_fin_ae {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ν : Measure α}
    {Y : ℕ → Ω → α} (hY : ∀ j, Measurable (Y j)) (hmap : ∀ j, μ.map (Y j) = ν)
    (hindep : Pairwise fun j l ↦ IndepFun (Y j) (Y l) μ)
    {S : Set α} (hS : MeasurableSet S) :
    ∀ᵐ ω ∂μ, Tendsto (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ)⁻¹ *
      ∑ j : Fin (m + 1), S.indicator (1 : α → ℝ) (Y j ω)) atTop (𝓝 (ν.real S)) := by
  let g : α → ℝ := S.indicator 1
  have hg_meas : Measurable g := measurable_const.indicator hS
  let X : ℕ → Ω → ℝ := fun j ω ↦ g (Y j ω)
  have hX_meas (j : ℕ) : Measurable (X j) := hg_meas.comp (hY j)
  have hX0_int : Integrable (X 0) μ := by
    refine Integrable.mono' (integrable_const (1 : ℝ)) (hX_meas 0).aestronglyMeasurable ?_
    exact ae_of_all μ fun ω ↦ by
      dsimp only [X, g]
      by_cases h0 : Y 0 ω ∈ S
      · rw [indicator_of_mem h0, Pi.one_apply, Real.norm_eq_abs, abs_one]
      · rw [indicator_of_notMem h0, norm_zero]; exact zero_le_one
  have hX_indep : Pairwise (Function.onFun (fun x1 x2 ↦ IndepFun x1 x2 μ) X) :=
    fun _ _ hjl ↦ (hindep hjl).comp hg_meas hg_meas
  have hX_ident (j : ℕ) : IdentDistrib (X j) (X 0) μ μ :=
    { aemeasurable_fst := (hX_meas j).aemeasurable
      aemeasurable_snd := (hX_meas 0).aemeasurable
      map_eq := by
        change μ.map (g ∘ Y j) = μ.map (g ∘ Y 0)
        rw [← Measure.map_map hg_meas (hY j), ← Measure.map_map hg_meas (hY 0), hmap j, hmap 0] }
  have h_int : ∫ ω, X 0 ω ∂μ = ν.real S := by
    have hpre : X 0 = (Y 0 ⁻¹' S).indicator 1 := rfl
    rw [hpre, integral_indicator_one (hY 0 hS), ← map_measureReal_apply (hY 0) hS, hmap 0]
  filter_upwards [strong_law_ae_real X hX0_int hX_indep hX_ident] with ω hω
  rw [h_int] at hω
  refine (hω.comp (tendsto_add_atTop_nat 1)).congr fun m ↦ ?_
  dsimp only [Function.comp_apply, X, g]
  rw [← Fin.sum_univ_eq_sum_range (fun j ↦ S.indicator (1 : α → ℝ) (Y j ω)) (m + 1), div_eq_inv_mul]

end InternalHelpers

/-! ### Section 1: Fixed-`m` Asymptotic FDR Control (Theorem 2.5(i) & Theorem A.3(i)) -/

section FixedMAsymptoticFDR

variable {𝒳 𝒴 Ω : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [MeasurableSpace Ω]

private lemma fixed_cal_bh_fdr_le {n m' : ℕ}
    {P Q : Measure (𝒳 × 𝒴)} {w : 𝒳 → ℝ} (h : IsCovariateShift P Q w)
    {M : ℝ} (hM : 0 < M) (hwM : ∀ x, w x ≤ M)
    [Preorder 𝒴] (hY_le : MeasurableSet {p : 𝒴 × 𝒴 | p.1 ≤ p.2})
    {V : 𝒳 → 𝒴 → ℝ} (hV_mono : IsMonotoneScore V) (hV : Measurable (Function.uncurry V))
    {Q_XYC : Measure ((𝒳 × 𝒴) × 𝒴)} [IsProbabilityMeasure Q_XYC]
    (hQ_fst : Q_XYC.map Prod.fst = Q)
    {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1)
    (z_cal : Fin (n + 1) → 𝒳 × 𝒴) :
    let μ_test := Measure.pi fun _ : Fin (m' + 1) ↦ Q_XYC.prod unitIntervalMeasure
    let δ := sSup {d : ℝ | ∃ v : ℝ, ∃ u ∈ Set.Icc (0 : ℝ) 1, ∃ w₀ ∈ Set.Icc (0 : ℝ) M,
      d = |randWeightedPValFromScores (fun i : Fin (n + 1) ↦ w (z_cal i).1)
        (fun i : Fin (n + 1) ↦ V (z_cal i).1 (z_cal i).2) w₀ v u -
        limitWeightedPValCDF Q V v u|}
    (∫ t_vec : Fin (m' + 1) → ((𝒳 × 𝒴) × 𝒴) × ℝ,
      selectiveFDP
        (bhRejectionSet q fun j : Fin (m' + 1) ↦
          randWeightedConformalPVal w V z_cal (t_vec j).1.1.1 (t_vec j).1.2 (t_vec j).2)
        (@Finset.filter (Fin (m' + 1)) (fun j ↦ (t_vec j).1.1.2 ≤ (t_vec j).1.2)
          (Classical.decPred _) Finset.univ)
      ∂μ_test) ≤ q + ((m' + 1 : ℕ) : ℝ) * δ := by
  classical
  intro μ_test δ
  have hQ_prob : IsProbabilityMeasure Q := h.isProbabilityMeasure_right
  let β := ((𝒳 × 𝒴) × 𝒴) × ℝ
  let ν_single : Measure β := Q_XYC.prod unitIntervalMeasure
  have hβ_ne : Nonempty β := by
    by_contra h0
    rw [not_nonempty_iff] at h0
    have hu := measure_univ (μ := ν_single)
    rw [univ_eq_empty_iff.mpr h0, measure_empty] at hu
    exact zero_ne_one hu
  let b₀ : β := Classical.choice hβ_ne
  have hδ_bdd := bddAbove_cal_pval_err Q h.weight_nonneg hV M z_cal
  have hδ_nonneg : 0 ≤ δ := cal_pval_err_nonneg Q h.weight_nonneg hV hM z_cal
  let p_single : β → ℝ := fun b ↦
    randWeightedConformalPVal w V z_cal b.1.1.1 b.1.2 b.2
  have hp_single_meas : Measurable p_single :=
    (measurable_randWeightedConformalPVal_joint h.measurable_weight hV).comp
      (measurable_const.prodMk measurable_id)
  let p_vec : (Fin (m' + 1) → β) → Fin (m' + 1) → ℝ := fun t_vec j ↦ p_single (t_vec j)
  have hnull_meas : MeasurableSet {b : β | b.1.1.2 ≤ b.1.2} :=
    ((measurable_snd.comp (measurable_fst.comp measurable_fst)).prodMk
      (measurable_snd.comp measurable_fst)) hY_le
  let coordTerm (j : Fin (m' + 1)) (t_vec : Fin (m' + 1) → β) : ℝ :=
    if (t_vec j).1.1.2 ≤ (t_vec j).1.2 ∧
        p_vec t_vec j ≤ bhThreshold (Fin (m' + 1)) q
          (stepUpLeaveOneOutCount (bhThreshold (Fin (m' + 1)) q) (p_vec t_vec) j)
    then (stepUpLeaveOneOutCount (bhThreshold (Fin (m' + 1)) q) (p_vec t_vec) j : ℝ)⁻¹
    else 0
  have h_fdp_decomp (t_vec : Fin (m' + 1) → β) :
      selectiveFDP (bhRejectionSet q (p_vec t_vec))
        (@Finset.filter (Fin (m' + 1)) (fun j ↦ (t_vec j).1.1.2 ≤ (t_vec j).1.2)
          (Classical.decPred _) Finset.univ) =
      ∑ j : Fin (m' + 1), coordTerm j t_vec := by
    rw [selectiveFDP_def]
    have hcard : (#(bhRejectionSet q (p_vec t_vec) ∩
        @Finset.filter (Fin (m' + 1)) (fun j ↦ (t_vec j).1.1.2 ≤ (t_vec j).1.2)
          (Classical.decPred _) Finset.univ) : ℝ) =
        ∑ j : Fin (m' + 1),
          if (t_vec j).1.1.2 ≤ (t_vec j).1.2 ∧ j ∈ bhRejectionSet q (p_vec t_vec)
          then (1 : ℝ) else 0 := by
      rw [Finset.sum_boole]; congr 1
      refine Finset.card_bij (fun j _ ↦ j) (fun _ hj ↦ by simpa [and_comm] using hj)
        (fun _ _ _ _ h ↦ h) (fun j hj ↦ ⟨j, by simpa [and_comm] using hj, rfl⟩)
    rw [hcard, div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hloo := bhRejectionSet_inv_card_eq_leaveOneOut hq.1.le (p_vec t_vec) j
    by_cases hnull : (t_vec j).1.1.2 ≤ (t_vec j).1.2
    · simp only [coordTerm, hnull, true_and, ← hloo]
      split_ifs <;> ring
    · simp [coordTerm, hnull]
  have hcoord_meas (j : Fin (m' + 1)) : Measurable (coordTerm j) := by
    have hK_meas : Measurable fun t_vec : Fin (m' + 1) → β ↦
        stepUpLeaveOneOutCount (bhThreshold (Fin (m' + 1)) q) (p_vec t_vec) j :=
      measurable_stepUpLeaveOneOutCount (bhThreshold (Fin (m' + 1)) q)
        (fun l ↦ hp_single_meas.comp (measurable_pi_apply l)) j
    have hthr_meas := (Measurable.of_discrete (f := bhThreshold (Fin (m' + 1)) q)).comp hK_meas
    have hinv_meas := (Measurable.of_discrete (f := fun k : ℕ ↦ (k : ℝ)⁻¹)).comp hK_meas
    have hS1 : MeasurableSet {t_vec : Fin (m' + 1) → β | (t_vec j).1.1.2 ≤ (t_vec j).1.2} :=
      show MeasurableSet ((fun t_vec : Fin (m' + 1) → β ↦ t_vec j) ⁻¹'
        {b : β | b.1.1.2 ≤ b.1.2}) from measurable_pi_apply j hnull_meas
    have hS2 : MeasurableSet {t_vec : Fin (m' + 1) → β |
        p_vec t_vec j ≤ bhThreshold (Fin (m' + 1)) q
          (stepUpLeaveOneOutCount (bhThreshold (Fin (m' + 1)) q) (p_vec t_vec) j)} :=
      measurableSet_le (hp_single_meas.comp (measurable_pi_apply j)) hthr_meas
    have h_ind_eq : coordTerm j =
        ({t_vec : Fin (m' + 1) → β | (t_vec j).1.1.2 ≤ (t_vec j).1.2} ∩
          {t_vec | p_vec t_vec j ≤ bhThreshold (Fin (m' + 1)) q
            (stepUpLeaveOneOutCount (bhThreshold (Fin (m' + 1)) q) (p_vec t_vec) j)}).indicator
          fun t_vec ↦
            (stepUpLeaveOneOutCount (bhThreshold (Fin (m' + 1)) q) (p_vec t_vec) j : ℝ)⁻¹ := by
      ext t_vec; simp [coordTerm, Set.indicator_apply, Set.mem_inter_iff]
    rw [h_ind_eq]
    exact hinv_meas.indicator (hS1.inter hS2)
  have hcoord_int (j : Fin (m' + 1)) : Integrable (coordTerm j) μ_test := by
    refine Integrable.mono' (integrable_const (1 : ℝ)) (hcoord_meas j).aestronglyMeasurable ?_
    exact ae_of_all _ fun t_vec ↦ by
      dsimp only [coordTerm]
      split_ifs
      · have h1 : 1 ≤ stepUpLeaveOneOutCount (bhThreshold (Fin (m' + 1)) q) (p_vec t_vec) j :=
          one_le_stepUpLeaveOneOutCount _ _ _
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        exact inv_le_one_of_one_le₀ (by exact_mod_cast h1)
      · rw [norm_zero]; exact zero_le_one
  have hcoord_bound (j : Fin (m' + 1)) :
      (∫ t_vec, coordTerm j t_vec ∂μ_test) ≤ q / ((m' + 1 : ℕ) : ℝ) + δ := by
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m' + 1) ↦ β) j
    let μ_rest : Measure (Fin m' → β) := Measure.pi fun _ : Fin m' ↦ ν_single
    have he_mp : MeasurePreserving e μ_test (ν_single.prod μ_rest) :=
      measurePreserving_piFinSuccAbove (fun _ : Fin (m' + 1) ↦ ν_single) j
    let K_rest (rest : Fin m' → β) : ℕ :=
      stepUpLeaveOneOutCount (bhThreshold (Fin (m' + 1)) q) (p_vec (e.symm (b₀, rest))) j
    let g_prod : β × (Fin m' → β) → ℝ := fun s ↦
      if s.1.1.1.2 ≤ s.1.1.2 ∧
          p_single s.1 ≤ bhThreshold (Fin (m' + 1)) q (K_rest s.2)
      then (K_rest s.2 : ℝ)⁻¹ else 0
    have h_comp_eq (t_vec : Fin (m' + 1) → β) : coordTerm j t_vec = g_prod (e t_vec) := by
      have he1 : (e t_vec).1 = t_vec j := rfl
      have hK_congr : stepUpLeaveOneOutCount (bhThreshold (Fin (m' + 1)) q) (p_vec t_vec) j =
          K_rest (e t_vec).2 := by
        refine stepUpLeaveOneOutCount_congr (bhThreshold (Fin (m' + 1)) q) fun l hlj ↦ ?_
        obtain ⟨l', rfl⟩ := Fin.exists_succAbove_eq hlj
        have hs : e.symm (b₀, (e t_vec).2) (j.succAbove l') = t_vec (j.succAbove l') :=
          congrArg (fun p : β × (Fin m' → β) ↦ p.2 l') (e.apply_symm_apply (b₀, (e t_vec).2))
        dsimp only [p_vec]; rw [hs]
      dsimp only [coordTerm, g_prod, p_vec]
      rw [he1, hK_congr]
    have hg_eq_comp : g_prod = coordTerm j ∘ e.symm := by
      ext s; rw [Function.comp_apply, h_comp_eq, e.apply_symm_apply]
    have hg_meas : Measurable g_prod := hg_eq_comp ▸ (hcoord_meas j).comp e.symm.measurable
    have hg_int : Integrable g_prod (ν_single.prod μ_rest) := by
      refine Integrable.mono' (integrable_const (1 : ℝ)) hg_meas.aestronglyMeasurable ?_
      exact ae_of_all _ fun s ↦ by
        rw [hg_eq_comp, Function.comp_apply]
        dsimp only [coordTerm]
        split_ifs
        · have h1 : 1 ≤ stepUpLeaveOneOutCount (bhThreshold (Fin (m' + 1)) q)
              (p_vec (e.symm s)) j := one_le_stepUpLeaveOneOutCount _ _ _
          rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
          exact inv_le_one_of_one_le₀ (by exact_mod_cast h1)
        · rw [norm_zero]; exact zero_le_one
    have h_inner (rest : Fin m' → β) :
        (∫ b, g_prod (b, rest) ∂ν_single) ≤ q / ((m' + 1 : ℕ) : ℝ) + δ := by
      set k := K_rest rest
      have hk_ge : 1 ≤ k := one_le_stepUpLeaveOneOutCount _ _ _
      set thr := bhThreshold (Fin (m' + 1)) q k
      have hthr_nn : 0 ≤ thr := bhThreshold_nonneg (Fin (m' + 1)) hq.1.le k
      set t_up := min 1 (thr + δ)
      have ht_up_mem : t_up ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨le_min zero_le_one (by linarith), min_le_left _ _⟩
      let S_ev : Set β := {b : β | b.1.1.2 ≤ b.1.2 ∧ p_single b ≤ thr}
      have hS_ev_meas : MeasurableSet S_ev :=
        hnull_meas.inter (measurableSet_le hp_single_meas measurable_const)
      have h_eq_ind : (fun b ↦ g_prod (b, rest)) = S_ev.indicator (fun _ ↦ (k : ℝ)⁻¹) := by
        ext b; dsimp only [g_prod, S_ev]
        by_cases hb : b.1.1.2 ≤ b.1.2 ∧ p_single b ≤ thr
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd hb h, indicator_of_mem hb]
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hb, indicator_of_notMem hb]
      rw [h_eq_ind, integral_indicator_const _ hS_ev_meas, smul_eq_mul]
      let S_pit : Set β :=
        {b : β | limitWeightedPValCDF Q V (V b.1.1.1 b.1.1.2) b.2 ≤ t_up}
      have h_sub_ae : ∀ᵐ b ∂ν_single, b ∈ S_ev → b ∈ S_pit := by
        have hu_ae : ∀ᵐ b : β ∂ν_single, b.2 ∈ Set.Icc (0 : ℝ) 1 := by
          refine Measure.quasiMeasurePreserving_snd.ae ?_
          rw [unitIntervalMeasure_def]; exact ae_restrict_mem measurableSet_Icc
        filter_upwards [hu_ae] with b hbu ⟨hnull, hp_le⟩
        have h_mono : limitWeightedPValCDF Q V (V b.1.1.1 b.1.1.2) b.2 ≤
            limitWeightedPValCDF Q V (V b.1.1.1 b.1.2) b.2 :=
          limitWeightedPValCDF_mono_v Q V hV hbu (hV_mono b.1.1.1 hnull)
        have h_err : |p_single b - limitWeightedPValCDF Q V (V b.1.1.1 b.1.2) b.2| ≤ δ := by
          dsimp only [p_single]; rw [randWeightedConformalPVal_def]
          exact le_csSup hδ_bdd ⟨V b.1.1.1 b.1.2, b.2, hbu, w b.1.1.1,
            ⟨h.weight_nonneg _, hwM _⟩, rfl⟩
        exact le_min (limitWeightedPValCDF_le_one Q V hV _ hbu.2)
          (by linarith [(abs_le.mp h_err).1])
      have h_meas_le : ν_single.real S_ev ≤ ν_single.real S_pit :=
        ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae h_sub_ae)
      have h_pit_eval : ν_single.real S_pit = t_up := by
        let proj : β → (𝒳 × 𝒴) × ℝ := Prod.map Prod.fst id
        have hproj_mp : MeasurePreserving proj ν_single (Q.prod unitIntervalMeasure) :=
          MeasurePreserving.prod ⟨measurable_fst, hQ_fst⟩ (MeasurePreserving.id _)
        have h_pre : S_pit = proj ⁻¹'
            {p : (𝒳 × 𝒴) × ℝ | limitWeightedPValCDF Q V (V p.1.1 p.1.2) p.2 ≤ t_up} := rfl
        have h_set_meas : MeasurableSet
            {p : (𝒳 × 𝒴) × ℝ | limitWeightedPValCDF Q V (V p.1.1 p.1.2) p.2 ≤ t_up} :=
          measurableSet_le ((measurable_limitWeightedPValCDF Q V hV).comp
            ((hV.comp measurable_fst).prodMk measurable_snd)) measurable_const
        rw [h_pre, ← map_measureReal_apply hproj_mp.measurable h_set_meas, hproj_mp.map_eq,
          unitIntervalMeasure_def]
        exact measureReal_limitWeightedPValCDF_le_eq Q V hV ht_up_mem
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_ge
      have h1_le_k : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge
      calc
        ν_single.real S_ev * (k : ℝ)⁻¹
          ≤ ν_single.real S_pit * (k : ℝ)⁻¹ :=
            mul_le_mul_of_nonneg_right h_meas_le (by positivity)
        _ = t_up * (k : ℝ)⁻¹ := by rw [h_pit_eval]
        _ ≤ (thr + δ) * (k : ℝ)⁻¹ :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
        _ = q / ((m' + 1 : ℕ) : ℝ) + δ * (k : ℝ)⁻¹ := by
            dsimp only [thr]; rw [add_mul, bhThreshold_def, Fintype.card_fin]
            congr 1; field_simp [hk_pos.ne']
        _ ≤ q / ((m' + 1 : ℕ) : ℝ) + δ := by
            nlinarith [inv_le_one_of_one_le₀ h1_le_k]
    calc
      (∫ t_vec, coordTerm j t_vec ∂μ_test)
        = ∫ t_vec, g_prod (e t_vec) ∂μ_test := integral_congr_ae (ae_of_all _ h_comp_eq)
      _ = ∫ s, g_prod s ∂(ν_single.prod μ_rest) := he_mp.integral_comp e.measurableEmbedding g_prod
      _ = ∫ rest, ∫ b, g_prod (b, rest) ∂ν_single ∂μ_rest := integral_prod_symm g_prod hg_int
      _ ≤ ∫ _rest, (q / ((m' + 1 : ℕ) : ℝ) + δ) ∂μ_rest :=
          integral_mono_of_nonneg (ae_of_all _ fun rest ↦ integral_nonneg fun b ↦ by
            dsimp only [g_prod]; split_ifs <;> positivity)
            (integrable_const _) (ae_of_all _ h_inner)
      _ = q / ((m' + 1 : ℕ) : ℝ) + δ := by simp
  calc
    (∫ t_vec, selectiveFDP (bhRejectionSet q (p_vec t_vec))
        (@Finset.filter (Fin (m' + 1)) (fun j ↦ (t_vec j).1.1.2 ≤ (t_vec j).1.2)
          (Classical.decPred _) Finset.univ) ∂μ_test)
      = ∫ t_vec, ∑ j : Fin (m' + 1), coordTerm j t_vec ∂μ_test :=
        integral_congr_ae (ae_of_all _ h_fdp_decomp)
    _ = ∑ j : Fin (m' + 1), ∫ t_vec, coordTerm j t_vec ∂μ_test :=
        integral_finset_sum_real Finset.univ fun j _ ↦ hcoord_int j
    _ ≤ ∑ _j : Fin (m' + 1), (q / ((m' + 1 : ℕ) : ℝ) + δ) :=
        Finset.sum_le_sum fun j _ ↦ hcoord_bound j
    _ = q + ((m' + 1 : ℕ) : ℝ) * δ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_add]
        have hm_ne : ((m' + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        field_simp [hm_ne]

/-- **Theorem 2.5(i) and Theorem A.3(i) (`\label{thm:fdr_asymp}`,
`sec2_pval.tex:138-139`, `appendix.tex:106-107`)** (eventual `ε`-form): for any fixed number of
test points `m`, `q ∈ (0, 1)`, covariate shift `IsCovariateShift P Q w` with uniformly bounded
weights `w ≤ M`, and monotone measurable score `V`, as `n → ∞` the selective FDR of `BH(q)`
applied to the randomized weighted conformal p-values is eventually `≤ q + ε` for every `ε > 0`,
without requiring any atomlessness assumption. -/
theorem eventually_bh_randWeightedConformalPVal_fdr_le {m : ℕ}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {P Q : Measure (𝒳 × 𝒴)} {w : 𝒳 → ℝ} (h : IsCovariateShift P Q w)
    {M : ℝ} (hM : 0 < M) (hwM : ∀ x, w x ≤ M)
    [Preorder 𝒴] (hY_le : MeasurableSet {p : 𝒴 × 𝒴 | p.1 ≤ p.2})
    {V : 𝒳 → 𝒴 → ℝ} (hV_mono : IsMonotoneScore V) (hV : Measurable (Function.uncurry V))
    {Q_XYC : Measure ((𝒳 × 𝒴) × 𝒴)} [IsProbabilityMeasure Q_XYC]
    (hQ_fst : Q_XYC.map Prod.fst = Q)
    {Z_cal : ℕ → Ω → 𝒳 × 𝒴} (hZ_cal : ∀ i, Measurable (Z_cal i))
    (hmap_cal : ∀ i, μ.map (Z_cal i) = P)
    (hindep_cal : Pairwise fun i j ↦ IndepFun (Z_cal i) (Z_cal j) μ)
    {Z_testC : ℕ → Ω → (𝒳 × 𝒴) × 𝒴} {U : ℕ → Ω → ℝ}
    (hZ_testC : ∀ j, Measurable (Z_testC j)) (hU : ∀ j, Measurable (U j))
    (hmap_test : ∀ j, μ.map (fun ω ↦ (Z_testC j ω, U j ω)) = Q_XYC.prod unitIntervalMeasure)
    (hindep_test : iIndepFun (fun j ω ↦ (Z_testC j ω, U j ω)) μ)
    (hindep_cal_test : IndepFun (fun ω i ↦ Z_cal i ω) (fun ω j ↦ (Z_testC j ω, U j ω)) μ)
    {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop,
      selectiveFDR μ
        (fun ω ↦ bhRejectionSet q fun j : Fin m ↦
          randWeightedConformalPVal w V (fun i : Fin (n + 1) ↦ Z_cal i ω)
            (Z_testC j ω).1.1 (Z_testC j ω).2 (U j ω))
        (fun ω ↦ @Finset.filter (Fin m) (fun j ↦ (Z_testC j ω).1.2 ≤ (Z_testC j ω).2)
          (Classical.decPred _) Finset.univ) ≤ q + ε := by
  classical
  cases m with
  | zero =>
    intro ε hε
    refine Eventually.of_forall fun n ↦ ?_
    rw [selectiveFDR_def]
    have h0 (ω : Ω) : selectiveFDP (bhRejectionSet q fun j : Fin 0 ↦
          randWeightedConformalPVal w V (fun i : Fin (n + 1) ↦ Z_cal i ω)
            (Z_testC j ω).1.1 (Z_testC j ω).2 (U j ω))
        (@Finset.filter (Fin 0) (fun j ↦ (Z_testC j ω).1.2 ≤ (Z_testC j ω).2)
          (Classical.decPred _) Finset.univ) = 0 := by
      rw [selectiveFDP_def, Finset.eq_empty_of_isEmpty (bhRejectionSet q _ ∩ _),
        Finset.card_empty, Nat.cast_zero, zero_div]
    simp_rw [h0, integral_zero]
    linarith [hq.1]
  | succ m' =>
    have hQ_prob : IsProbabilityMeasure Q := h.isProbabilityMeasure_right
    let β := ((𝒳 × 𝒴) × 𝒴) × ℝ
    let μ_test : Measure (Fin (m' + 1) → β) :=
      Measure.pi fun _ : Fin (m' + 1) ↦ Q_XYC.prod unitIntervalMeasure
    let Φ_cal (n : ℕ) (ω : Ω) : Fin (n + 1) → 𝒳 × 𝒴 := fun i ↦ Z_cal i ω
    let Φ_test (ω : Ω) : Fin (m' + 1) → β := fun j ↦ (Z_testC j ω, U j ω)
    have hΦ_cal_meas (n : ℕ) : Measurable (Φ_cal n) :=
      measurable_pi_iff.mpr fun i ↦ hZ_cal i
    have hΦ_test_meas : Measurable Φ_test :=
      measurable_pi_iff.mpr fun j ↦ (hZ_testC j).prodMk (hU j)
    have h_test_law : μ.map Φ_test = μ_test := by
      have hind_fin : iIndepFun (fun (j : Fin (m' + 1)) (ω : Ω) ↦ (Z_testC j ω, U j ω)) μ :=
        hindep_test.precomp Fin.val_injective
      have hae_fin : ∀ j : Fin (m' + 1), AEMeasurable (fun ω ↦ (Z_testC j ω, U j ω)) μ :=
        fun j ↦ ((hZ_testC j).prodMk (hU j)).aemeasurable
      rw [(iIndepFun_iff_map_fun_eq_pi_map hae_fin).mp hind_fin]
      congr 1; funext j; exact hmap_test j
    have h_indep_fin (n : ℕ) : IndepFun (Φ_cal n) Φ_test μ := by
      have hproj1 : Measurable fun f : ℕ → 𝒳 × 𝒴 ↦ fun i : Fin (n + 1) ↦ f i :=
        measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (i : ℕ)
      have hproj2 : Measurable fun g : ℕ → β ↦ fun j : Fin (m' + 1) ↦ g j :=
        measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (j : ℕ)
      exact hindep_cal_test.comp hproj1 hproj2
    let fdpFun (n : ℕ) (p : (Fin (n + 1) → 𝒳 × 𝒴) × (Fin (m' + 1) → β)) : ℝ :=
      selectiveFDP
        (bhRejectionSet q fun j : Fin (m' + 1) ↦
          randWeightedConformalPVal w V p.1 (p.2 j).1.1.1 (p.2 j).1.2 (p.2 j).2)
        (@Finset.filter (Fin (m' + 1)) (fun j ↦ (p.2 j).1.1.2 ≤ (p.2 j).1.2)
          (Classical.decPred _) Finset.univ)
    have hfdp_meas (n : ℕ) : Measurable (fdpFun n) :=
      measurable_selectiveFDP_bh hq.1.le
        (fun j ↦ (measurable_randWeightedConformalPVal_joint h.measurable_weight hV).comp
          (measurable_fst.prodMk ((measurable_pi_apply j).comp measurable_snd)))
        (fun j ↦ (((measurable_snd.comp (measurable_fst.comp measurable_fst)).prodMk
          (measurable_snd.comp measurable_fst)).comp
          ((measurable_pi_apply j).comp measurable_snd)) hY_le)
    let G (n : ℕ) (ω : Ω) : ℝ := ∫ t_vec, fdpFun n (Φ_cal n ω, t_vec) ∂μ_test
    have hG_meas (n : ℕ) : Measurable (G n) :=
      ((hfdp_meas n).stronglyMeasurable.integral_prod_right').measurable.comp (hΦ_cal_meas n)
    have hG_nonneg (n : ℕ) (ω : Ω) : 0 ≤ G n ω :=
      integral_nonneg fun _ ↦ selectiveFDP_nonneg _ _
    have hG_le_one (n : ℕ) (ω : Ω) : G n ω ≤ 1 :=
      (integral_mono_of_nonneg (ae_of_all _ fun _ ↦ selectiveFDP_nonneg _ _)
        (integrable_const 1) (ae_of_all _ fun _ ↦ selectiveFDP_le_one _ _)).trans_eq (by simp)
    have h_fdr_eq (n : ℕ) :
        selectiveFDR μ
          (fun ω ↦ bhRejectionSet q fun j : Fin (m' + 1) ↦
            randWeightedConformalPVal w V (fun i : Fin (n + 1) ↦ Z_cal i ω)
              (Z_testC j ω).1.1 (Z_testC j ω).2 (U j ω))
          (fun ω ↦ @Finset.filter (Fin (m' + 1)) (fun j ↦ (Z_testC j ω).1.2 ≤ (Z_testC j ω).2)
            (Classical.decPred _) Finset.univ) = ∫ ω, G n ω ∂μ := by
      rw [selectiveFDR_def]
      have hmap_joint : μ.map (fun ω ↦ (Φ_cal n ω, Φ_test ω)) = (μ.map (Φ_cal n)).prod μ_test :=
        h_test_law ▸ (indepFun_iff_map_prod_eq_prod_map_map (hΦ_cal_meas n).aemeasurable
          hΦ_test_meas.aemeasurable).mp (h_indep_fin n)
      have hprob_cal : IsProbabilityMeasure (μ.map (Φ_cal n)) :=
        (Measure.isProbabilityMeasure_map_iff (hΦ_cal_meas n).aemeasurable).mpr inferInstance
      have hfdp_int : Integrable (fdpFun n) ((μ.map (Φ_cal n)).prod μ_test) :=
        Integrable.mono' (integrable_const 1) (hfdp_meas n).aestronglyMeasurable
          (ae_of_all _ fun _ ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (selectiveFDP_nonneg _ _)]
            exact selectiveFDP_le_one _ _)
      calc
        (∫ ω, fdpFun n (Φ_cal n ω, Φ_test ω) ∂μ)
          = ∫ p, fdpFun n p ∂((μ.map (Φ_cal n)).prod μ_test) := by
            rw [← hmap_joint, integral_map ((hΦ_cal_meas n).prodMk hΦ_test_meas).aemeasurable
              (hfdp_meas n).aestronglyMeasurable]
        _ = ∫ z_cal, ∫ t_vec, fdpFun n (z_cal, t_vec) ∂μ_test ∂(μ.map (Φ_cal n)) :=
            integral_prod (fdpFun n) hfdp_int
        _ = ∫ ω, G n ω ∂μ :=
            integral_map (hΦ_cal_meas n).aemeasurable
              ((hfdp_meas n).stronglyMeasurable.integral_prod_right').aestronglyMeasurable
    have hex_ae_zero : ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ max (G n ω - q) 0) atTop (𝓝 0) := by
      filter_upwards [tendsto_sSup_randWeightedPValFromScores_ae h hZ_cal hmap_cal hindep_cal
        hV hM] with ω hω
      have h_mul : Tendsto (fun n : ℕ ↦ ((m' + 1 : ℕ) : ℝ) *
          sSup {d : ℝ | ∃ v : ℝ, ∃ u ∈ Set.Icc (0 : ℝ) 1, ∃ w₀ ∈ Set.Icc (0 : ℝ) M,
            d = |randWeightedPValFromScores (fun i : Fin (n + 1) ↦ w (Z_cal i ω).1)
              (fun i : Fin (n + 1) ↦ V (Z_cal i ω).1 (Z_cal i ω).2) w₀ v u -
              limitWeightedPValCDF Q V v u|}) atTop (𝓝 0) := by
        simpa using hω.const_mul ((m' + 1 : ℕ) : ℝ)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_mul
        (fun _ ↦ le_max_right _ 0) fun n ↦ max_le ?_ (mul_nonneg (by positivity)
          (cal_pval_err_nonneg Q h.weight_nonneg hV hM (Φ_cal n ω)))
      linarith [fixed_cal_bh_fdr_le (m' := m') h hM hwM hY_le hV_mono hV hQ_fst hq (Φ_cal n ω)]
    intro ε hε
    filter_upwards [eventually_integral_le_of_ae_tendsto_max_sub hq.1 hG_meas hG_nonneg hG_le_one
      hex_ae_zero ε hε] with n hn
    rwa [h_fdr_eq n]

/-- **Theorem 2.5(i) and Theorem A.3(i) (`\label{thm:fdr_asymp}`,
`sec2_pval.tex:138-139`, `appendix.tex:106-107`)** (`limsup` form): for fixed `m`,
`limsup_{n → ∞} FDR ≤ q` under covariate shift with uniformly bounded weights, without any
atomlessness hypothesis. -/
theorem limsup_bh_randWeightedConformalPVal_fdr_le {m : ℕ}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {P Q : Measure (𝒳 × 𝒴)} {w : 𝒳 → ℝ} (h : IsCovariateShift P Q w)
    {M : ℝ} (hM : 0 < M) (hwM : ∀ x, w x ≤ M)
    [Preorder 𝒴] (hY_le : MeasurableSet {p : 𝒴 × 𝒴 | p.1 ≤ p.2})
    {V : 𝒳 → 𝒴 → ℝ} (hV_mono : IsMonotoneScore V) (hV : Measurable (Function.uncurry V))
    {Q_XYC : Measure ((𝒳 × 𝒴) × 𝒴)} [IsProbabilityMeasure Q_XYC]
    (hQ_fst : Q_XYC.map Prod.fst = Q)
    {Z_cal : ℕ → Ω → 𝒳 × 𝒴} (hZ_cal : ∀ i, Measurable (Z_cal i))
    (hmap_cal : ∀ i, μ.map (Z_cal i) = P)
    (hindep_cal : Pairwise fun i j ↦ IndepFun (Z_cal i) (Z_cal j) μ)
    {Z_testC : ℕ → Ω → (𝒳 × 𝒴) × 𝒴} {U : ℕ → Ω → ℝ}
    (hZ_testC : ∀ j, Measurable (Z_testC j)) (hU : ∀ j, Measurable (U j))
    (hmap_test : ∀ j, μ.map (fun ω ↦ (Z_testC j ω, U j ω)) = Q_XYC.prod unitIntervalMeasure)
    (hindep_test : iIndepFun (fun j ω ↦ (Z_testC j ω, U j ω)) μ)
    (hindep_cal_test : IndepFun (fun ω i ↦ Z_cal i ω) (fun ω j ↦ (Z_testC j ω, U j ω)) μ)
    {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    Filter.limsup (fun n : ℕ ↦ ((selectiveFDR μ
        (fun ω ↦ bhRejectionSet q fun j : Fin m ↦
          randWeightedConformalPVal w V (fun i : Fin (n + 1) ↦ Z_cal i ω)
            (Z_testC j ω).1.1 (Z_testC j ω).2 (U j ω))
        (fun ω ↦ @Finset.filter (Fin m) (fun j ↦ (Z_testC j ω).1.2 ≤ (Z_testC j ω).2)
          (Classical.decPred _) Finset.univ) : ℝ) : EReal)) atTop ≤ (q : EReal) :=
  limsup_ereal_le_of_eventually_le
    (eventually_bh_randWeightedConformalPVal_fdr_le h hM hwM hY_le hV_mono hV hQ_fst
      hZ_cal hmap_cal hindep_cal hZ_testC hU hmap_test hindep_test hindep_cal_test hq)

end FixedMAsymptoticFDR

/-! ### Section 2: Asymptotic BH Ratio, Threshold, Selective Power, and Joint FDR Upper Bound -/

section JointBHAsymptotics

variable {𝒳 𝒴 Ω : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [MeasurableSpace Ω]

/-- Asymptotic Benjamini--Hochberg ratio
`G_∞(t) := t / ℙ(F(V(X_{n+j}, C_{n+j}), U_j) ≤ t)` with `0 / 0 = 0` and `t / 0 = ∞` for `t > 0`
(`appendix.tex:112-114`). -/
noncomputable def asympBHRatio (Q : Measure (𝒳 × 𝒴)) (Q_XYC : Measure ((𝒳 × 𝒴) × 𝒴))
    (V : 𝒳 → 𝒴 → ℝ) (t : ℝ) : ℝ≥0∞ :=
  if t = 0 then 0 else ENNReal.ofReal t / ENNReal.ofReal (asympPValCDF Q Q_XYC V t)

theorem asympBHRatio_def (Q : Measure (𝒳 × 𝒴)) (Q_XYC : Measure ((𝒳 × 𝒴) × 𝒴))
    (V : 𝒳 → 𝒴 → ℝ) (t : ℝ) :
    asympBHRatio Q Q_XYC V t =
      if t = 0 then 0 else ENNReal.ofReal t / ENNReal.ofReal (asympPValCDF Q Q_XYC V t) := by rfl

/-- Asymptotic Benjamini--Hochberg threshold `t^* = sup {t ∈ [0, 1] : G_∞(t) ≤ q}`
(`appendix.tex:123`). -/
noncomputable def asympBHThreshold (Q : Measure (𝒳 × 𝒴)) (Q_XYC : Measure ((𝒳 × 𝒴) × 𝒴))
    (V : 𝒳 → 𝒴 → ℝ) (q : ℝ) : ℝ :=
  sSup {t ∈ Set.Icc (0 : ℝ) 1 | asympBHRatio Q Q_XYC V t ≤ ENNReal.ofReal q}

theorem asympBHThreshold_def (Q : Measure (𝒳 × 𝒴)) (Q_XYC : Measure ((𝒳 × 𝒴) × 𝒴))
    (V : 𝒳 → 𝒴 → ℝ) (q : ℝ) :
    asympBHThreshold Q Q_XYC V q =
      sSup {t ∈ Set.Icc (0 : ℝ) 1 | asympBHRatio Q Q_XYC V t ≤ ENNReal.ofReal q} := by rfl

/-- Selective power `𝔼[|ℛ ∩ ℋ₁| / max(|ℋ₁|, 1)]` (`appendix.tex:869`). -/
noncomputable def selectivePower {m : ℕ} (μ : Measure Ω) (R H1 : Ω → Finset (Fin m)) : ℝ :=
  ∫ ω, (#(R ω ∩ H1 ω) : ℝ) / max (#(H1 ω) : ℝ) 1 ∂μ

theorem selectivePower_def {m : ℕ} (μ : Measure Ω) (R H1 : Ω → Finset (Fin m)) :
    selectivePower μ R H1 = ∫ ω, (#(R ω ∩ H1 ω) : ℝ) / max (#(H1 ω) : ℝ) 1 ∂μ := by rfl

theorem asympBHRatio_le_iff (Q : Measure (𝒳 × 𝒴)) (Q_XYC : Measure ((𝒳 × 𝒴) × 𝒴))
    (V : 𝒳 → 𝒴 → ℝ) {q : ℝ} (hq : 0 ≤ q) {t : ℝ} (ht : 0 ≤ t) :
    asympBHRatio Q Q_XYC V t ≤ ENNReal.ofReal q ↔ t ≤ q * asympPValCDF Q Q_XYC V t := by
  rw [asympBHRatio_def]
  by_cases ht0 : t = 0
  · subst ht0
    simp only [↓reduceIte, zero_le, true_iff]
    exact mul_nonneg hq (asympPValCDF_nonneg Q Q_XYC V 0)
  · have ht_pos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h ht0]
    by_cases hcdf0 : asympPValCDF Q Q_XYC V t = 0
    · rw [hcdf0, ENNReal.ofReal_zero, ENNReal.div_zero (ENNReal.ofReal_pos.mpr ht_pos).ne',
        mul_zero]
      exact ⟨fun htop ↦ absurd (top_unique htop) ENNReal.ofReal_ne_top,
        fun hle ↦ absurd hle ht_pos.not_ge⟩
    · have hcdf_pos : 0 < asympPValCDF Q Q_XYC V t :=
        lt_of_le_of_ne (asympPValCDF_nonneg Q Q_XYC V t) (Ne.symm hcdf0)
      rw [ENNReal.div_le_iff (ENNReal.ofReal_pos.mpr hcdf_pos).ne' ENNReal.ofReal_ne_top,
        ← ENNReal.ofReal_mul hq, ENNReal.ofReal_le_ofReal_iff (mul_nonneg hq hcdf_pos.le)]

theorem asympBHRatio_lt_iff (Q : Measure (𝒳 × 𝒴)) (Q_XYC : Measure ((𝒳 × 𝒴) × 𝒴))
    (V : 𝒳 → 𝒴 → ℝ) {q : ℝ} (hq : 0 < q) {t : ℝ} (ht : 0 < t) :
    asympBHRatio Q Q_XYC V t < ENNReal.ofReal q ↔ t < q * asympPValCDF Q Q_XYC V t := by
  rw [asympBHRatio_def, ite_eq_right_iff.mpr fun h ↦ absurd h ht.ne']
  by_cases hcdf0 : asympPValCDF Q Q_XYC V t = 0
  · rw [hcdf0, ENNReal.ofReal_zero, ENNReal.div_zero (ENNReal.ofReal_pos.mpr ht).ne', mul_zero]
    exact ⟨fun htop ↦ absurd htop not_top_lt, fun hlt ↦ absurd hlt ht.not_gt⟩
  · have hcdf_pos : 0 < asympPValCDF Q Q_XYC V t :=
      lt_of_le_of_ne (asympPValCDF_nonneg Q Q_XYC V t) (Ne.symm hcdf0)
    rw [ENNReal.div_lt_iff (Or.inl (ENNReal.ofReal_pos.mpr hcdf_pos).ne')
        (Or.inl ENNReal.ofReal_ne_top),
      ← ENNReal.ofReal_mul hq.le, ENNReal.ofReal_lt_ofReal_iff (mul_pos hq hcdf_pos)]

/-- Equivalent characterization `asympBHThreshold Q Q_XYC V q = sup {t ∈ [0, 1] : t ≤ q * F_∞(t)}`
for `0 ≤ q`. -/
theorem asympBHThreshold_eq_sSup_le_mul (Q : Measure (𝒳 × 𝒴)) (Q_XYC : Measure ((𝒳 × 𝒴) × 𝒴))
    (V : 𝒳 → 𝒴 → ℝ) {q : ℝ} (hq : 0 ≤ q) :
    asympBHThreshold Q Q_XYC V q =
      sSup {t ∈ Set.Icc (0 : ℝ) 1 | t ≤ q * asympPValCDF Q Q_XYC V t} := by
  rw [asympBHThreshold_def]
  congr 1; ext t
  exact and_congr_right fun ht ↦ asympBHRatio_le_iff Q Q_XYC V hq ht.1

/-- **Theorem 2.5(ii) and Theorem A.3(ii-a) (`\label{thm:fdr_asymp}`,
`sec2_pval.tex:140`, `appendix.tex:108-121`)** (eventual `ε`-form): when `G_∞(t') < q` for some
`t' ∈ (0, 1]`, as `(m, n) → (∞, ∞)` the selective FDR of `BH(q)` applied to the randomized weighted
conformal p-values is eventually `≤ q + ε` for every `ε > 0`, without requiring any atomlessness
assumption. -/
theorem eventually_joint_bh_randWeightedConformalPVal_fdr_le
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {P Q : Measure (𝒳 × 𝒴)} {w : 𝒳 → ℝ} (h : IsCovariateShift P Q w)
    {M : ℝ} (hM : 0 < M) (hwM : ∀ x, w x ≤ M)
    [Preorder 𝒴] (hY_le : MeasurableSet {p : 𝒴 × 𝒴 | p.1 ≤ p.2})
    {V : 𝒳 → 𝒴 → ℝ} (hV_mono : IsMonotoneScore V) (hV : Measurable (Function.uncurry V))
    {Q_XYC : Measure ((𝒳 × 𝒴) × 𝒴)} [IsProbabilityMeasure Q_XYC]
    (hQ_fst : Q_XYC.map Prod.fst = Q)
    {Z_cal : ℕ → Ω → 𝒳 × 𝒴} (hZ_cal : ∀ i, Measurable (Z_cal i))
    (hmap_cal : ∀ i, μ.map (Z_cal i) = P)
    (hindep_cal : Pairwise fun i j ↦ IndepFun (Z_cal i) (Z_cal j) μ)
    {Z_testC : ℕ → Ω → (𝒳 × 𝒴) × 𝒴} {U : ℕ → Ω → ℝ}
    (hZ_testC : ∀ j, Measurable (Z_testC j)) (hU : ∀ j, Measurable (U j))
    (hmap_test : ∀ j, μ.map (fun ω ↦ (Z_testC j ω, U j ω)) = Q_XYC.prod unitIntervalMeasure)
    (hindep_test : Pairwise fun j l ↦
      IndepFun (fun ω ↦ (Z_testC j ω, U j ω)) (fun ω ↦ (Z_testC l ω, U l ω)) μ)
    {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1)
    (hex : ∃ t' ∈ Set.Ioc (0 : ℝ) 1, asympBHRatio Q Q_XYC V t' < ENNReal.ofReal q) :
    ∀ ε > 0, ∀ᶠ mn : ℕ × ℕ in atTop ×ˢ atTop,
      selectiveFDR μ
        (fun ω ↦ bhRejectionSet q fun j : Fin (mn.1 + 1) ↦
          randWeightedConformalPVal w V (fun i : Fin (mn.2 + 1) ↦ Z_cal i ω)
            (Z_testC j ω).1.1 (Z_testC j ω).2 (U j ω))
        (fun ω ↦ @Finset.filter (Fin (mn.1 + 1)) (fun j ↦ (Z_testC j ω).1.2 ≤ (Z_testC j ω).2)
          (Classical.decPred _) Finset.univ) ≤ q + ε := by
  classical
  have hQ_prob : IsProbabilityMeasure Q := h.isProbabilityMeasure_right
  obtain ⟨t', ht'_mem, ht'_lt⟩ := hex
  have ht'_mul : t' < q * asympPValCDF Q Q_XYC V t' :=
    (asympBHRatio_lt_iff Q Q_XYC V hq.1 ht'_mem.1).mp ht'_lt
  have ht'_lt1 : t' < 1 := by
    nlinarith [asympPValCDF_le_one Q Q_XYC V t', hq.1, hq.2]
  set η := min ((1 - t') / 2) ((q * asympPValCDF Q Q_XYC V t' - t') / 2)
  have hη_pos : 0 < η := lt_min (by linarith) (by linarith)
  set t₂ := t' + η
  have ht₂_pos : 0 < t₂ := by linarith [ht'_mem.1]
  have ht₂_le1 : t₂ ≤ 1 := by
    linarith [min_le_left ((1 - t') / 2) ((q * asympPValCDF Q Q_XYC V t' - t') / 2)]
  have ht₂_lt : t₂ < q * asympPValCDF Q Q_XYC V t' := by
    linarith [min_le_right ((1 - t') / 2) ((q * asympPValCDF Q Q_XYC V t' - t') / 2)]
  let β := ((𝒳 × 𝒴) × 𝒴) × ℝ
  let Y_test : ℕ → Ω → β := fun j ω ↦ (Z_testC j ω, U j ω)
  have hY_meas (j : ℕ) : Measurable (Y_test j) := (hZ_testC j).prodMk (hU j)
  let S_t' : Set β := {p | limitWeightedPValCDF Q V (V p.1.1.1 p.1.2) p.2 ≤ t'}
  have hS_t'_meas : MeasurableSet S_t' :=
    measurableSet_le (measurable_asympPValFun Q hV) measurable_const
  have hae_slln_t' := tendsto_avg_indicator_fin_ae hY_meas hmap_test hindep_test hS_t'_meas
  have hpit_meas : Measurable fun p : β ↦ limitWeightedPValCDF Q V (V p.1.1.1 p.1.1.2) p.2 :=
    (measurable_limitWeightedPValCDF Q V hV).comp
      ((hV.comp (measurable_fst.comp measurable_fst)).prodMk measurable_snd)
  let W_pit : ℕ → Ω → ℝ := fun j ω ↦
    limitWeightedPValCDF Q V (V (Z_testC j ω).1.1 (Z_testC j ω).1.2) (U j ω)
  have hW_meas (j : ℕ) : Measurable (W_pit j) := hpit_meas.comp (hY_meas j)
  have hcdf_u (s : ℝ) : cdf unitIntervalMeasure s = max 0 (min s 1) := by
    rw [cdf_eq_real, Measure.real, unitIntervalMeasure_def,
      Measure.restrict_apply measurableSet_Iic]
    rcases le_total s 0 with hs0 | hs0
    · have h_sub : Iic s ∩ Icc (0 : ℝ) 1 ⊆ {0} := fun y ⟨hy1, hy2, _⟩ ↦
        mem_singleton_iff.mpr (le_antisymm (hy1.trans hs0) hy2)
      rw [measure_mono_null h_sub (measure_singleton _), ENNReal.toReal_zero,
        min_eq_left (hs0.trans zero_le_one), max_eq_left hs0]
    · rcases le_total s 1 with hs1 | hs1
      · have h_eq : Iic s ∩ Icc (0 : ℝ) 1 = Icc 0 s := by
          ext y; simp only [mem_inter_iff, mem_Iic, mem_Icc]
          exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, h2.trans hs1⟩⟩
        rw [h_eq, Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal hs0, min_eq_left hs1,
          max_eq_right hs0]
      · have h_eq : Iic s ∩ Icc (0 : ℝ) 1 = Icc 0 1 := by
          ext y; simp only [mem_inter_iff, mem_Iic, mem_Icc]
          exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨h.2.trans hs1, h⟩⟩
        rw [h_eq, Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal zero_le_one,
          min_eq_right hs1, max_eq_right zero_le_one]
  have hW_law (j : ℕ) : μ.map (W_pit j) = unitIntervalMeasure := by
    have hcomp : W_pit j = (fun p : (𝒳 × 𝒴) × ℝ ↦ limitWeightedPValCDF Q V (V p.1.1 p.1.2) p.2) ∘
        (Prod.map Prod.fst id) ∘ Y_test j := rfl
    have hf1 : Measurable fun p : (𝒳 × 𝒴) × ℝ ↦ limitWeightedPValCDF Q V (V p.1.1 p.1.2) p.2 :=
      (measurable_limitWeightedPValCDF Q V hV).comp ((hV.comp measurable_fst).prodMk measurable_snd)
    have hproj_mp : MeasurePreserving (Prod.map Prod.fst (id : ℝ → ℝ))
        (Q_XYC.prod unitIntervalMeasure) (Q.prod unitIntervalMeasure) :=
      MeasurePreserving.prod ⟨measurable_fst, hQ_fst⟩ (MeasurePreserving.id _)
    have hmap1 : μ.map (W_pit j) = (Q.prod unitIntervalMeasure).map
        (fun p : (𝒳 × 𝒴) × ℝ ↦ limitWeightedPValCDF Q V (V p.1.1 p.1.2) p.2) := by
      rw [hcomp, ← Measure.map_map hf1 (hproj_mp.measurable.comp (hY_meas j)),
        ← Measure.map_map hproj_mp.measurable (hY_meas j), hmap_test j, hproj_mp.map_eq]
    have hprob1 : IsProbabilityMeasure (μ.map (W_pit j)) :=
      (Measure.isProbabilityMeasure_map_iff (hW_meas j).aemeasurable).mpr inferInstance
    have hu_qu : ∀ᵐ p : (𝒳 × 𝒴) × ℝ ∂(Q.prod unitIntervalMeasure), p.2 ∈ Set.Icc (0 : ℝ) 1 := by
      refine Measure.quasiMeasurePreserving_snd.ae ?_
      rw [unitIntervalMeasure_def]; exact ae_restrict_mem measurableSet_Icc
    rw [← Measure.cdf_eq_iff]; ext t
    rw [hmap1, Measure.cdf_map _ _ hf1.aemeasurable t, hcdf_u t]
    rcases le_total t 0 with ht0 | ht0
    · rcases eq_or_lt_of_le ht0 with rfl | ht_neg
      · rw [min_eq_left zero_le_one, max_eq_left le_rfl, unitIntervalMeasure_def]
        exact measureReal_limitWeightedPValCDF_le_eq Q V hV ⟨le_rfl, zero_le_one⟩
      · have hae_nn : ∀ᵐ p : (𝒳 × 𝒴) × ℝ ∂(Q.prod unitIntervalMeasure),
            0 ≤ limitWeightedPValCDF Q V (V p.1.1 p.1.2) p.2 :=
          hu_qu.mono fun _ hp ↦ limitWeightedPValCDF_nonneg Q V _ hp.1
        have hnull : (Q.prod unitIntervalMeasure)
            ((fun p : (𝒳 × 𝒴) × ℝ ↦ limitWeightedPValCDF Q V (V p.1.1 p.1.2) p.2) ⁻¹' Iic t) =
            0 :=
          measure_mono_null_ae
            (Eventually.of_forall fun _ hp ↦ not_le.mpr (lt_of_le_of_lt hp ht_neg))
            (ae_iff.mp hae_nn)
        rw [Measure.real, hnull, ENNReal.toReal_zero, min_eq_left (ht0.trans zero_le_one),
          max_eq_left ht0]
    · rcases le_total t 1 with ht1 | ht1
      · rw [min_eq_left ht1, max_eq_right ht0, unitIntervalMeasure_def]
        exact measureReal_limitWeightedPValCDF_le_eq Q V hV ⟨ht0, ht1⟩
      · have hae_le1 : ∀ᵐ p : (𝒳 × 𝒴) × ℝ ∂(Q.prod unitIntervalMeasure),
            limitWeightedPValCDF Q V (V p.1.1 p.1.2) p.2 ≤ t :=
          hu_qu.mono fun _ hp ↦ (limitWeightedPValCDF_le_one Q V hV _ hp.2).trans ht1
        rw [Measure.real, le_antisymm prob_le_one (by
          rw [← measure_univ (μ := Q.prod unitIntervalMeasure)]
          exact measure_mono_ae (hae_le1.mono fun _ hp _ ↦ hp)), ENNReal.toReal_one,
          min_eq_right ht1, max_eq_right zero_le_one]
  have hW_indep : Pairwise fun j l ↦ IndepFun (W_pit j) (W_pit l) μ :=
    fun _ _ hjl ↦ (hindep_test hjl).comp hpit_meas hpit_meas
  have hU_mem := ae_all_mem_Icc_of_map_prod_unitInterval hZ_testC hU hmap_test
  let fdp (mn : ℕ × ℕ) (ω : Ω) : ℝ :=
    selectiveFDP
      (bhRejectionSet q fun j : Fin (mn.1 + 1) ↦
        randWeightedConformalPVal w V (fun i : Fin (mn.2 + 1) ↦ Z_cal i ω)
          (Z_testC j ω).1.1 (Z_testC j ω).2 (U j ω))
      (@Finset.filter (Fin (mn.1 + 1)) (fun j ↦ (Z_testC j ω).1.2 ≤ (Z_testC j ω).2)
        (Classical.decPred _) Finset.univ)
  have hfdp_meas (mn : ℕ × ℕ) : Measurable (fdp mn) := by
    have hcal_m : Measurable fun ω ↦ fun i : Fin (mn.2 + 1) ↦ Z_cal i ω :=
      measurable_pi_iff.mpr fun i ↦ hZ_cal i
    exact measurable_selectiveFDP_bh hq.1.le
      (fun j ↦ (measurable_randWeightedConformalPVal_joint h.measurable_weight hV).comp
        (hcal_m.prodMk (hY_meas j)))
      (fun j ↦ (((measurable_snd.comp measurable_fst).prodMk measurable_snd).comp (hZ_testC j))
        hY_le)
  have hex_ae_zero :
      ∀ᵐ ω ∂μ, Tendsto (fun mn : ℕ × ℕ ↦ max (fdp mn ω - q) 0) (atTop ×ˢ atTop) (𝓝 0) := by
    have hq_pos : 0 < q := hq.1
    filter_upwards [hU_mem, tendsto_sSup_randWeightedPValFromScores_ae h hZ_cal hmap_cal hindep_cal
      hV hM, hae_slln_t', tendsto_sSup_abs_empiricalCdf_sub_cdf_ae hW_meas hW_law hW_indep]
      with ω hω_u hω_cal hω_slln hω_ks
    rw [Metric.tendsto_nhds]
    intro ε hε
    set ε_k := min (η / 2) (ε * t₂ / (2 * q))
    have hε_k_pos : 0 < ε_k := lt_min (half_pos hη_pos) (by positivity)
    have hev_n := hω_cal.eventually (Metric.ball_mem_nhds 0 hε_k_pos)
    have h_lim_gt : t₂ / q < (Q_XYC.prod unitIntervalMeasure).real S_t' := by
      rw [show (Q_XYC.prod unitIntervalMeasure).real S_t' = asympPValCDF Q Q_XYC V t' by
        rw [asympPValCDF_def]]
      exact (div_lt_iff₀ hq.1).mpr (by linarith)
    have hev_m1 := hω_slln.eventually (Ioi_mem_nhds h_lim_gt)
    have hev_m2 := hω_ks.eventually (Metric.ball_mem_nhds 0 (by positivity : 0 < ε * t₂ / (2 * q)))
    rw [Filter.eventually_prod_iff]
    refine ⟨_, hev_m1.and hev_m2, _, hev_n, fun {m} ⟨hm1, hm2⟩ {n} hn ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (le_max_right _ 0)]
    rw [Real.dist_eq, sub_zero] at hn hm2
    set δ := sSup {d : ℝ | ∃ v : ℝ, ∃ u ∈ Set.Icc (0 : ℝ) 1, ∃ w₀ ∈ Set.Icc (0 : ℝ) M,
      d = |randWeightedPValFromScores (fun i : Fin (n + 1) ↦ w (Z_cal i ω).1)
        (fun i : Fin (n + 1) ↦ V (Z_cal i ω).1 (Z_cal i ω).2) w₀ v u -
        limitWeightedPValCDF Q V v u|}
    have hδ_bdd := bddAbove_cal_pval_err Q h.weight_nonneg hV M (fun i : Fin (n + 1) ↦ Z_cal i ω)
    have hδ_nn : 0 ≤ δ :=
      cal_pval_err_nonneg Q h.weight_nonneg hV hM (fun i : Fin (n + 1) ↦ Z_cal i ω)
    have hδ_lt : δ < ε_k := by rwa [abs_of_nonneg hδ_nn] at hn
    have hδ_lt_η : δ < η := hδ_lt.trans_le ((min_le_left _ _).trans (by linarith))
    set ks := sSup (Set.range fun s : ℝ ↦
      |empiricalCdf (fun j ↦ W_pit j ω) m s - cdf unitIntervalMeasure s|)
    have hks_bdd := bddAbove_empiricalCdf_err (fun j ↦ W_pit j ω) m unitIntervalMeasure
    have hks_nn : 0 ≤ ks := (abs_nonneg _).trans (le_csSup hks_bdd ⟨0, rfl⟩)
    have hks_lt : ks < ε * t₂ / (2 * q) := by rwa [abs_of_nonneg hks_nn] at hm2
    let pVec : Fin (m + 1) → ℝ := fun j ↦
      randWeightedConformalPVal w V (fun i : Fin (n + 1) ↦ Z_cal i ω)
        (Z_testC j ω).1.1 (Z_testC j ω).2 (U j ω)
    set τ := storeyBHThreshold q pVec
    have hτ_ge_t₂ : t₂ ≤ τ := by
      refine le_storeyBHThreshold_of_le pVec ⟨ht₂_pos.le, ht₂_le1⟩ ?_
      have hsum_le : (∑ j : Fin (m + 1), S_t'.indicator (1 : β → ℝ) (Y_test j ω)) ≤
          ∑ j : Fin (m + 1), if pVec j ≤ t₂ then (1 : ℝ) else 0 := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        by_cases hj : Y_test j ω ∈ S_t'
        · have hp_err : |pVec j - limitWeightedPValCDF Q V (V (Z_testC j ω).1.1 (Z_testC j ω).2)
              (U j ω)| ≤ δ := by
            dsimp only [pVec]; rw [randWeightedConformalPVal_def]
            exact le_csSup hδ_bdd ⟨V (Z_testC j ω).1.1 (Z_testC j ω).2, U j ω, hω_u j,
              w (Z_testC j ω).1.1, ⟨h.weight_nonneg _, hwM _⟩, rfl⟩
          have hp_le : pVec j ≤ t₂ := by
            have h1 : limitWeightedPValCDF Q V (V (Z_testC j ω).1.1 (Z_testC j ω).2) (U j ω) ≤
                t' := hj
            linarith [(abs_le.mp hp_err).2]
          rw [indicator_of_mem hj, Pi.one_apply, ite_eq_left_iff.mpr fun h ↦ absurd hp_le h]
        · rw [indicator_of_notMem hj]; split_ifs <;> norm_num
      have hm_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      have h1 : t₂ < q * (((m + 1 : ℕ) : ℝ)⁻¹ *
          ∑ j : Fin (m + 1), S_t'.indicator (1 : β → ℝ) (Y_test j ω)) :=
        mul_comm _ q ▸ (div_lt_iff₀ hq.1).mp hm1
      have h2 : ((m + 1 : ℕ) : ℝ) * t₂ ≤ q *
          ∑ j : Fin (m + 1), S_t'.indicator (1 : β → ℝ) (Y_test j ω) := by
        have hmul := mul_le_mul_of_nonneg_left h1.le hm_pos.le
        rwa [← mul_assoc, mul_comm ((m + 1 : ℕ) : ℝ) q, mul_assoc,
          mul_inv_cancel_left₀ hm_pos.ne'] at hmul
      exact h2.trans (mul_le_mul_of_nonneg_left hsum_le hq.1.le)
    have hτ_pos : 0 < τ := lt_of_lt_of_le ht₂_pos hτ_ge_t₂
    have hfdp_eq := selectiveFDP_bhRejectionSet_eq_of_storeyBHThreshold_pos (Nat.succ_pos m)
      ⟨hq.1, hq.2.le⟩ pVec
      (@Finset.filter (Fin (m + 1)) (fun j ↦ (Z_testC j ω).1.2 ≤ (Z_testC j ω).2)
        (Classical.decPred _) Finset.univ) hτ_pos
    set t_up := min 1 (τ + δ)
    have ht_up_mem : t_up ∈ Set.Icc (0 : ℝ) 1 := ⟨le_min zero_le_one (by linarith), min_le_left _ _⟩
    have hsum_pit : ((m + 1 : ℕ) : ℝ)⁻¹ * (∑ j : Fin (m + 1),
          if pVec j ≤ τ ∧ j ∈ @Finset.filter (Fin (m + 1))
              (fun j ↦ (Z_testC j ω).1.2 ≤ (Z_testC j ω).2) (Classical.decPred _) Finset.univ
          then (1 : ℝ) else 0) ≤ empiricalCdf (fun j ↦ W_pit j ω) m t_up := by
      rw [empiricalCdf_apply, ← Fin.sum_univ_eq_sum_range]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) (by positivity)
      by_cases hj : pVec j ≤ τ ∧ j ∈ @Finset.filter (Fin (m + 1))
          (fun j ↦ (Z_testC j ω).1.2 ≤ (Z_testC j ω).2) (Classical.decPred _) Finset.univ
      · have hnull : (Z_testC j ω).1.2 ≤ (Z_testC j ω).2 := by simpa using hj.2
        have h_mono : W_pit j ω ≤ limitWeightedPValCDF Q V (V (Z_testC j ω).1.1 (Z_testC j ω).2)
            (U j ω) :=
          limitWeightedPValCDF_mono_v Q V hV (hω_u j) (hV_mono (Z_testC j ω).1.1 hnull)
        have h_err : |pVec j - limitWeightedPValCDF Q V (V (Z_testC j ω).1.1 (Z_testC j ω).2)
            (U j ω)| ≤ δ := by
          dsimp only [pVec]; rw [randWeightedConformalPVal_def]
          exact le_csSup hδ_bdd ⟨V (Z_testC j ω).1.1 (Z_testC j ω).2, U j ω, hω_u j,
            w (Z_testC j ω).1.1, ⟨h.weight_nonneg _, hwM _⟩, rfl⟩
        have hW_le : W_pit j ω ≤ t_up := le_min
          (limitWeightedPValCDF_le_one Q V hV _ (hω_u j).2)
          (by linarith [(abs_le.mp h_err).1, hj.1])
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hj h, indicator_of_mem hW_le, Pi.one_apply]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hj]
        exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
    have hemp_le : empiricalCdf (fun j ↦ W_pit j ω) m t_up ≤ τ + δ + ks := by
      have hdiff : |empiricalCdf (fun j ↦ W_pit j ω) m t_up - cdf unitIntervalMeasure t_up| ≤ ks :=
        le_csSup hks_bdd ⟨t_up, rfl⟩
      rw [hcdf_u t_up, min_eq_left ht_up_mem.2, max_eq_right ht_up_mem.1] at hdiff
      linarith [(abs_le.mp hdiff).2, min_le_right (1 : ℝ) (τ + δ)]
    have hfdp_bound : fdp (m, n) ω - q ≤ q * (δ + ks) / t₂ := by
      have h1 : fdp (m, n) ω ≤ q * ((τ + δ + ks) / τ) := by
        dsimp only [fdp]; rw [hfdp_eq]
        exact mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right (hsum_pit.trans hemp_le) hτ_pos.le) hq.1.le
      have h2 : q * ((τ + δ + ks) / τ) - q = q * (δ + ks) / τ := by
        field_simp [hτ_pos.ne']; ring
      have h3 : q * (δ + ks) / τ ≤ q * (δ + ks) / t₂ :=
        div_le_div_of_nonneg_left (mul_nonneg hq.1.le (add_nonneg hδ_nn hks_nn)) ht₂_pos hτ_ge_t₂
      linarith
    have h_strict : q * (δ + ks) / t₂ < ε := by
      have hδ_small : δ < ε * t₂ / (2 * q) := hδ_lt.trans_le (min_le_right _ _)
      rw [div_lt_iff₀ ht₂_pos]
      have hsum : δ + ks < ε * t₂ / q :=
        (add_lt_add hδ_small hks_lt).trans_eq (by field_simp [hq.1.ne']; ring)
      have hmul := mul_lt_mul_of_pos_left hsum hq.1
      rwa [mul_div_cancel₀ _ hq.1.ne'] at hmul
    exact max_lt (hfdp_bound.trans_lt h_strict) hε
  intro ε hε
  filter_upwards [eventually_integral_le_of_ae_tendsto_max_sub hq.1 hfdp_meas
    (fun _ _ ↦ selectiveFDP_nonneg _ _) (fun _ _ ↦ selectiveFDP_le_one _ _) hex_ae_zero ε hε]
    with mn hmn
  rw [selectiveFDR_def]; exact hmn

/-- **Theorem 2.5(ii) and Theorem A.3(ii-a) (`\label{thm:fdr_asymp}`,
`sec2_pval.tex:140`, `appendix.tex:108-121`)** (`limsup` form):
`limsup_{(m, n) → (∞, ∞)} FDR ≤ q` without requiring `NullSingletonClass`. -/
theorem limsup_joint_bh_randWeightedConformalPVal_fdr_le
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {P Q : Measure (𝒳 × 𝒴)} {w : 𝒳 → ℝ} (h : IsCovariateShift P Q w)
    {M : ℝ} (hM : 0 < M) (hwM : ∀ x, w x ≤ M)
    [Preorder 𝒴] (hY_le : MeasurableSet {p : 𝒴 × 𝒴 | p.1 ≤ p.2})
    {V : 𝒳 → 𝒴 → ℝ} (hV_mono : IsMonotoneScore V) (hV : Measurable (Function.uncurry V))
    {Q_XYC : Measure ((𝒳 × 𝒴) × 𝒴)} [IsProbabilityMeasure Q_XYC]
    (hQ_fst : Q_XYC.map Prod.fst = Q)
    {Z_cal : ℕ → Ω → 𝒳 × 𝒴} (hZ_cal : ∀ i, Measurable (Z_cal i))
    (hmap_cal : ∀ i, μ.map (Z_cal i) = P)
    (hindep_cal : Pairwise fun i j ↦ IndepFun (Z_cal i) (Z_cal j) μ)
    {Z_testC : ℕ → Ω → (𝒳 × 𝒴) × 𝒴} {U : ℕ → Ω → ℝ}
    (hZ_testC : ∀ j, Measurable (Z_testC j)) (hU : ∀ j, Measurable (U j))
    (hmap_test : ∀ j, μ.map (fun ω ↦ (Z_testC j ω, U j ω)) = Q_XYC.prod unitIntervalMeasure)
    (hindep_test : Pairwise fun j l ↦
      IndepFun (fun ω ↦ (Z_testC j ω, U j ω)) (fun ω ↦ (Z_testC l ω, U l ω)) μ)
    {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1)
    (hex : ∃ t' ∈ Set.Ioc (0 : ℝ) 1, asympBHRatio Q Q_XYC V t' < ENNReal.ofReal q) :
    Filter.limsup (fun mn : ℕ × ℕ ↦ ((selectiveFDR μ
        (fun ω ↦ bhRejectionSet q fun j : Fin (mn.1 + 1) ↦
          randWeightedConformalPVal w V (fun i : Fin (mn.2 + 1) ↦ Z_cal i ω)
            (Z_testC j ω).1.1 (Z_testC j ω).2 (U j ω))
        (fun ω ↦ @Finset.filter (Fin (mn.1 + 1)) (fun j ↦ (Z_testC j ω).1.2 ≤ (Z_testC j ω).2)
          (Classical.decPred _) Finset.univ) : ℝ) : EReal)) (atTop ×ˢ atTop) ≤ (q : EReal) :=
  limsup_ereal_le_of_eventually_le
    (eventually_joint_bh_randWeightedConformalPVal_fdr_le h hM hwM hY_le hV_mono hV hQ_fst
      hZ_cal hmap_cal hindep_cal hZ_testC hU hmap_test hindep_test hq hex)

end JointBHAsymptotics

/-! ### Section 3: Threshold Continuity and Storey BH Threshold Convergence -/

section StoreyThresholdConvergence

variable {𝒳 𝒴 Ω : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [MeasurableSpace Ω]

private lemma asympBHThreshold_pos_and_le_q
    (Q : Measure (𝒳 × 𝒴)) (Q_XYC : Measure ((𝒳 × 𝒴) × 𝒴)) [IsProbabilityMeasure Q_XYC]
    (V : 𝒳 → 𝒴 → ℝ) {q : ℝ} (hq : 0 < q)
    (hex : ∃ t' ∈ Set.Ioc (0 : ℝ) 1, asympBHRatio Q Q_XYC V t' < ENNReal.ofReal q) :
    0 < asympBHThreshold Q Q_XYC V q ∧ asympBHThreshold Q Q_XYC V q ≤ q := by
  rw [asympBHThreshold_eq_sSup_le_mul Q Q_XYC V hq.le]
  obtain ⟨t', ht'_mem, ht'_lt⟩ := hex
  have ht'_S : t' ∈ {t ∈ Set.Icc (0 : ℝ) 1 | t ≤ q * asympPValCDF Q Q_XYC V t} :=
    ⟨⟨ht'_mem.1.le, ht'_mem.2⟩, ((asympBHRatio_lt_iff Q Q_XYC V hq ht'_mem.1).mp ht'_lt).le⟩
  exact ⟨ht'_mem.1.trans_le (le_csSup ⟨1, fun _ ht ↦ ht.1.2⟩ ht'_S),
    csSup_le ⟨t', ht'_S⟩ fun t ht ↦ by nlinarith [asympPValCDF_le_one Q Q_XYC V t, ht.2]⟩

/-- Under the left-neighborhood strict-crossing condition at `t^* = asympBHThreshold Q Q_XYC V q`,
the asymptotic p-value law assigns zero probability to `{t^*}` and satisfies the fixed-point
equation `t^* = q * asympPValCDF Q Q_XYC V t^*` — automatically guaranteeing continuity of
`asympPValCDF` at `t^*` without assuming global atomlessness. -/
theorem asympPValLaw_singleton_threshold_eq_zero
    (Q : Measure (𝒳 × 𝒴)) [IsProbabilityMeasure Q]
    (Q_XYC : Measure ((𝒳 × 𝒴) × 𝒴)) [IsProbabilityMeasure Q_XYC]
    {V : 𝒳 → 𝒴 → ℝ} (hV : Measurable (Function.uncurry V))
    {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1)
    (hex : ∃ t' ∈ Set.Ioc (0 : ℝ) 1, asympBHRatio Q Q_XYC V t' < ENNReal.ofReal q)
    (hleft : ∀ ε > 0, ∃ t ∈ Set.Ioo (asympBHThreshold Q Q_XYC V q - ε)
      (asympBHThreshold Q Q_XYC V q), asympBHRatio Q Q_XYC V t < ENNReal.ofReal q) :
    let t_star := asympBHThreshold Q Q_XYC V q
    (Q_XYC.prod unitIntervalMeasure).real
        {p | limitWeightedPValCDF Q V (V p.1.1.1 p.1.2) p.2 = t_star} = 0 ∧
      t_star = q * asympPValCDF Q Q_XYC V t_star := by
  intro t_star
  set S : Set ℝ := {t ∈ Set.Icc (0 : ℝ) 1 | t ≤ q * asympPValCDF Q Q_XYC V t}
  have ht_eq : t_star = sSup S := asympBHThreshold_eq_sSup_le_mul Q Q_XYC V hq.1.le
  have hS_bdd : BddAbove S := ⟨1, fun _ ht ↦ ht.1.2⟩
  obtain ⟨ht_pos, ht_le_q⟩ := asympBHThreshold_pos_and_le_q Q Q_XYC V hq.1 hex
  have ht_lt1 : t_star < 1 := ht_le_q.trans_lt hq.2
  have h_le_lt : t_star ≤ q * (Q_XYC.prod unitIntervalMeasure).real
      {p | limitWeightedPValCDF Q V (V p.1.1.1 p.1.2) p.2 < t_star} := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨t, ht_Ioo, ht_lt⟩ := hleft (min ε (t_star / 2)) (lt_min hε (half_pos ht_pos))
    have ht_p : 0 < t := by linarith [ht_Ioo.1, min_le_right ε (t_star / 2)]
    have htm : t < q * asympPValCDF Q Q_XYC V t :=
      (asympBHRatio_lt_iff Q Q_XYC V hq.1 ht_p).mp ht_lt
    have h_mono : asympPValCDF Q Q_XYC V t ≤ (Q_XYC.prod unitIntervalMeasure).real
        {p | limitWeightedPValCDF Q V (V p.1.1.1 p.1.2) p.2 < t_star} := by
      rw [asympPValCDF_def]
      exact measureReal_mono fun _ hp ↦ lt_of_le_of_lt hp ht_Ioo.2
    have h1 : t_star - ε < t := lt_of_le_of_lt (sub_le_sub_left (min_le_left _ _) t_star) ht_Ioo.1
    nlinarith [hq.1]
  have h_ge_le : q * asympPValCDF Q Q_XYC V t_star ≤ t_star := by
    by_contra hlt
    push Not at hlt
    set δ := min ((1 - t_star) / 2) ((q * asympPValCDF Q Q_XYC V t_star - t_star) / 2)
    have hδ_pos : 0 < δ := lt_min (by linarith) (by linarith)
    set s := t_star + δ
    have hs_le1 : s ≤ 1 := by
      linarith [min_le_left ((1 - t_star) / 2) ((q * asympPValCDF Q Q_XYC V t_star - t_star) / 2)]
    have hs_S : s ∈ S := by
      refine ⟨⟨by linarith, hs_le1⟩, ?_⟩
      have h_mono : asympPValCDF Q Q_XYC V t_star ≤ asympPValCDF Q Q_XYC V s :=
        monotone_asympPValCDF Q Q_XYC V (by linarith)
      have hs_lt : s < q * asympPValCDF Q Q_XYC V t_star := by
        have h2 := min_le_right ((1 - t_star) / 2)
          ((q * asympPValCDF Q Q_XYC V t_star - t_star) / 2)
        linarith
      nlinarith [hq.1]
    have hs_le : s ≤ t_star := ht_eq ▸ le_csSup hS_bdd hs_S
    linarith
  have h_split : asympPValCDF Q Q_XYC V t_star =
      (Q_XYC.prod unitIntervalMeasure).real
        {p | limitWeightedPValCDF Q V (V p.1.1.1 p.1.2) p.2 < t_star} +
      (Q_XYC.prod unitIntervalMeasure).real
        {p | limitWeightedPValCDF Q V (V p.1.1.1 p.1.2) p.2 = t_star} := by
    rw [asympPValCDF_def]
    have h_union : {p : ((𝒳 × 𝒴) × 𝒴) × ℝ |
          limitWeightedPValCDF Q V (V p.1.1.1 p.1.2) p.2 ≤ t_star} =
        {p | limitWeightedPValCDF Q V (V p.1.1.1 p.1.2) p.2 < t_star} ∪
        {p | limitWeightedPValCDF Q V (V p.1.1.1 p.1.2) p.2 = t_star} := by
      ext p; simp only [mem_union, mem_ofPred_eq]; exact le_iff_lt_or_eq
    have h_disj : Disjoint
        {p : ((𝒳 × 𝒴) × 𝒴) × ℝ | limitWeightedPValCDF Q V (V p.1.1.1 p.1.2) p.2 < t_star}
        {p | limitWeightedPValCDF Q V (V p.1.1.1 p.1.2) p.2 = t_star} :=
      Set.disjoint_iff.mpr fun p ⟨h1, h2⟩ ↦
        (ne_of_lt (h1 : limitWeightedPValCDF Q V (V p.1.1.1 p.1.2) p.2 < t_star)) h2
    have h_eq_meas : MeasurableSet
        {p : ((𝒳 × 𝒴) × 𝒴) × ℝ | limitWeightedPValCDF Q V (V p.1.1.1 p.1.2) p.2 = t_star} :=
      measurableSet_eq_fun (measurable_asympPValFun Q hV) measurable_const
    rw [h_union, measureReal_union h_disj h_eq_meas]
  have h_atom_nn : 0 ≤ (Q_XYC.prod unitIntervalMeasure).real
      {p | limitWeightedPValCDF Q V (V p.1.1.1 p.1.2) p.2 = t_star} := measureReal_nonneg
  have h_atom_zero : (Q_XYC.prod unitIntervalMeasure).real
      {p | limitWeightedPValCDF Q V (V p.1.1.1 p.1.2) p.2 = t_star} = 0 := by nlinarith [hq.1]
  exact ⟨h_atom_zero, by nlinarith⟩

/-- Almost-sure convergence of the Storey BH threshold `storeyBHThreshold q (pVec mn ω)` to
`asympBHThreshold Q Q_XYC V q` as `(m, n) → (∞, ∞)` without assuming global atomlessness
(`appendix.tex:847-849`). -/
theorem tendsto_storeyBHThreshold_ae
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {P Q : Measure (𝒳 × 𝒴)} {w : 𝒳 → ℝ} (h : IsCovariateShift P Q w)
    {M : ℝ} (hM : 0 < M) (hwM : ∀ x, w x ≤ M)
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
      (asympBHThreshold Q Q_XYC V q), asympBHRatio Q Q_XYC V t < ENNReal.ofReal q) :
    ∀ᵐ ω ∂μ, Tendsto (fun mn : ℕ × ℕ ↦ storeyBHThreshold q (fun j : Fin (mn.1 + 1) ↦
        randWeightedConformalPVal w V (fun i : Fin (mn.2 + 1) ↦ Z_cal i ω)
          (Z_testC j ω).1.1 (Z_testC j ω).2 (U j ω)))
      (atTop ×ˢ atTop) (𝓝 (asympBHThreshold Q Q_XYC V q)) := by
  classical
  have hQ_prob : IsProbabilityMeasure Q := h.isProbabilityMeasure_right
  have hq_pos : 0 < q := hq.1
  set ν := asympPValLaw Q Q_XYC V
  have hν_prob : IsProbabilityMeasure ν := isProbabilityMeasure_asympPValLaw Q Q_XYC hV
  set t_star := asympBHThreshold Q Q_XYC V q
  have ht_eq : t_star = sSup {t ∈ Set.Icc (0 : ℝ) 1 | t ≤ q * asympPValCDF Q Q_XYC V t} :=
    asympBHThreshold_eq_sSup_le_mul Q Q_XYC V hq.1.le
  obtain ⟨ht_pos, ht_le_q⟩ := asympBHThreshold_pos_and_le_q Q Q_XYC V hq.1 hex
  have ht_lt1 : t_star < 1 := ht_le_q.trans_lt hq.2
  have hφ_meas := measurable_asympPValFun Q hV
  let X_inf : ℕ → Ω → ℝ := fun j ω ↦
    limitWeightedPValCDF Q V (V (Z_testC j ω).1.1 (Z_testC j ω).2) (U j ω)
  have hX_meas (j : ℕ) : Measurable (X_inf j) := hφ_meas.comp ((hZ_testC j).prodMk (hU j))
  have hX_map (j : ℕ) : μ.map (X_inf j) = ν := by
    rw [show X_inf j = (fun p : ((𝒳 × 𝒴) × 𝒴) × ℝ ↦
        limitWeightedPValCDF Q V (V p.1.1.1 p.1.2) p.2) ∘ fun ω ↦ (Z_testC j ω, U j ω) from rfl,
      ← Measure.map_map hφ_meas ((hZ_testC j).prodMk (hU j)), hmap_test j, ← asympPValLaw_def]
  have hX_indep : Pairwise fun j l ↦ IndepFun (X_inf j) (X_inf l) μ :=
    fun _ _ hjl ↦ (hindep_test hjl).comp hφ_meas hφ_meas
  have hU_mem := ae_all_mem_Icc_of_map_prod_unitInterval hZ_testC hU hmap_test
  have h_upper_gap : ∀ a ∈ Set.Ioo t_star 1, ∃ γ > 0, ∃ δ₀ > 0,
      ∀ t ∈ Set.Icc a 1, q * cdf ν (t + δ₀) ≤ t - γ := by
    intro a ha
    have h_pt (s : ℝ) (hs : s ∈ Set.Icc a 1) :
        ∃ r > 0, ∃ γs > 0, ∀ t ∈ Set.Ioo (s - r) (s + r), q * cdf ν (t + r) ≤ t - γs := by
      have hs_gt : t_star < s := lt_of_lt_of_le ha.1 hs.1
      have hs_strict : q * cdf ν s < s := by
        by_contra hle; push Not at hle
        rw [← asympPValCDF_eq_cdf Q Q_XYC hV s] at hle
        have hs_mem : s ∈ {t ∈ Set.Icc (0 : ℝ) 1 | t ≤ q * asympPValCDF Q Q_XYC V t} :=
          ⟨⟨by linarith, hs.2⟩, hle⟩
        have hs_le : s ≤ t_star := ht_eq ▸ le_csSup ⟨1, fun _ ht ↦ ht.1.2⟩ hs_mem
        linarith
      set gap := s - q * cdf ν s
      have hgap_pos : 0 < gap := sub_pos.mpr hs_strict
      have hrc : ContinuousWithinAt (cdf ν) (Set.Ici s) s := (cdf ν).right_continuous s
      rw [Metric.continuousWithinAt_iff] at hrc
      obtain ⟨r₁, hr₁_pos, hr₁⟩ := hrc (gap / (4 * q)) (by positivity)
      set r := min (r₁ / 3) (gap / 4)
      have hr_pos : 0 < r := lt_min (by positivity) (by positivity)
      refine ⟨r, hr_pos, gap / 4, by positivity, fun t ht ↦ ?_⟩
      have h_s2r_dist : dist (s + 2 * r) s < r₁ := by
        rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (by linarith)]
        linarith [min_le_left (r₁ / 3) (gap / 4)]
      have hcdf_close := hr₁ (Set.mem_Ici.mpr (by linarith)) h_s2r_dist
      rw [Real.dist_eq] at hcdf_close
      have hcdf_mono : cdf ν (t + r) ≤ cdf ν (s + 2 * r) := (cdf ν).mono (by linarith [ht.2])
      have hcdf_ub : cdf ν (t + r) ≤ cdf ν s + gap / (4 * q) := by
        linarith [(abs_lt.mp hcdf_close).2]
      have hq_mul : q * cdf ν (t + r) ≤ q * cdf ν s + gap / 4 := by
        have hm := mul_le_mul_of_nonneg_left hcdf_ub hq.1.le
        have hcalc : q * (cdf ν s + gap / (4 * q)) = q * cdf ν s + gap / 4 := by
          field_simp [hq.1.ne']
        linarith
      linarith [ht.1, min_le_right (r₁ / 3) (gap / 4)]
    choose r hr_pos γs hγs_pos hball using fun s : {x // x ∈ Set.Icc a 1} ↦ h_pt s.1 s.2
    obtain ⟨F, hF_cov⟩ := isCompact_Icc.elim_finite_subcover
      (fun s : {x // x ∈ Set.Icc a 1} ↦ Set.Ioo (s.1 - r s) (s.1 + r s)) (fun _ ↦ isOpen_Ioo)
      (fun x hx ↦ mem_iUnion.mpr ⟨⟨x, hx⟩, by
        simp only [mem_Ioo]; constructor <;> linarith [hr_pos ⟨x, hx⟩]⟩)
    have hF_ne : F.Nonempty := by
      by_contra h0; rw [Finset.not_nonempty_iff_eq_empty] at h0
      have := hF_cov ⟨le_rfl, ha.2.le⟩; simp [h0] at this
    refine ⟨F.inf' hF_ne γs, (Finset.lt_inf'_iff hF_ne).mpr fun s _ ↦ hγs_pos s,
      F.inf' hF_ne r, (Finset.lt_inf'_iff hF_ne).mpr fun s _ ↦ hr_pos s, fun t ht ↦ ?_⟩
    obtain ⟨s, hsF, hts⟩ := mem_iUnion₂.mp (hF_cov ht)
    have hmono : cdf ν (t + F.inf' hF_ne r) ≤ cdf ν (t + r s) :=
      (cdf ν).mono (by linarith [Finset.inf'_le r hsF])
    nlinarith [hq.1, hball s t hts, Finset.inf'_le γs hsF]
  filter_upwards [hU_mem, tendsto_sSup_randWeightedPValFromScores_ae h hZ_cal hmap_cal hindep_cal
    hV hM, tendsto_sSup_abs_empiricalCdf_sub_cdf_ae hX_meas hX_map hX_indep]
    with ω hω_u hω_cal hω_ks
  rw [Metric.tendsto_nhds]; intro ε hε
  set ε₀ := min (ε / 2) (min (t_star / 2) ((1 - t_star) / 2))
  have hε₀_pos : 0 < ε₀ := lt_min (half_pos hε) (lt_min (half_pos ht_pos) (by linarith))
  obtain ⟨t₁, ht₁_Ioo, ht₁_lt⟩ := hleft ε₀ hε₀_pos
  have ht₁_pos : 0 < t₁ := by
    have h1 := (min_le_right (ε / 2) (min (t_star / 2) ((1 - t_star) / 2))).trans
      (min_le_left (t_star / 2) ((1 - t_star) / 2))
    linarith [ht₁_Ioo.1]
  have ht₁_mul : t₁ < q * asympPValCDF Q Q_XYC V t₁ :=
    (asympBHRatio_lt_iff Q Q_XYC V hq.1 ht₁_pos).mp ht₁_lt
  set η_l := min ((t_star - t₁) / 2) ((q * asympPValCDF Q Q_XYC V t₁ - t₁) / 2)
  have hη_l_pos : 0 < η_l := lt_min (by linarith [ht₁_Ioo.2]) (by linarith)
  set t₂ := t₁ + η_l
  have ht₂_pos : 0 < t₂ := by linarith
  have ht₂_gt : t_star - ε < t₂ := by
    linarith [ht₁_Ioo.1, min_le_left (ε / 2) (min (t_star / 2) ((1 - t_star) / 2))]
  have ht₂_le1 : t₂ ≤ 1 := by
    linarith [ht₁_Ioo.2, min_le_left ((t_star - t₁) / 2) ((q * asympPValCDF Q Q_XYC V t₁ - t₁) / 2)]
  have ht₂_gap : 0 < q * asympPValCDF Q Q_XYC V t₁ - t₂ := by
    linarith [min_le_right ((t_star - t₁) / 2) ((q * asympPValCDF Q Q_XYC V t₁ - t₁) / 2)]
  have ht_eps_lt1 : t_star + ε₀ < 1 := by
    have h1 := (min_le_right (ε / 2) (min (t_star / 2) ((1 - t_star) / 2))).trans
      (min_le_right (t_star / 2) ((1 - t_star) / 2))
    linarith
  obtain ⟨γ_u, hγ_u_pos, δ_u, hδ_u_pos, h_upper⟩ :=
    h_upper_gap (t_star + ε₀) ⟨by linarith, ht_eps_lt1⟩
  have h2q_pos : 0 < 2 * q := by linarith
  have hev_n := hω_cal.eventually (Metric.ball_mem_nhds 0 (lt_min hη_l_pos hδ_u_pos))
  have hev_m := hω_ks.eventually (Metric.ball_mem_nhds 0
    (lt_min (div_pos ht₂_gap h2q_pos) (div_pos hγ_u_pos h2q_pos)))
  rw [Filter.eventually_prod_iff]
  refine ⟨_, hev_m, _, hev_n, fun {m} hm {n} hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero] at hm hn
  set δ := sSup {d : ℝ | ∃ v : ℝ, ∃ u ∈ Set.Icc (0 : ℝ) 1, ∃ w₀ ∈ Set.Icc (0 : ℝ) M,
    d = |randWeightedPValFromScores (fun i : Fin (n + 1) ↦ w (Z_cal i ω).1)
      (fun i : Fin (n + 1) ↦ V (Z_cal i ω).1 (Z_cal i ω).2) w₀ v u -
      limitWeightedPValCDF Q V v u|}
  have hδ_bdd := bddAbove_cal_pval_err Q h.weight_nonneg hV M (fun i : Fin (n + 1) ↦ Z_cal i ω)
  have hδ_nn : 0 ≤ δ :=
    cal_pval_err_nonneg Q h.weight_nonneg hV hM (fun i : Fin (n + 1) ↦ Z_cal i ω)
  have hδ_lt : δ < min η_l δ_u := by rwa [abs_of_nonneg hδ_nn] at hn
  have hδ_lt_η : δ < η_l := hδ_lt.trans_le (min_le_left _ _)
  have hδ_lt_δu : δ < δ_u := hδ_lt.trans_le (min_le_right _ _)
  set ks := sSup (Set.range fun s : ℝ ↦ |empiricalCdf (fun j ↦ X_inf j ω) m s - cdf ν s|)
  have hks_bdd := bddAbove_empiricalCdf_err (fun j ↦ X_inf j ω) m ν
  have hks_nn : 0 ≤ ks := (abs_nonneg _).trans (le_csSup hks_bdd ⟨0, rfl⟩)
  have hks_lt : ks < min ((q * asympPValCDF Q Q_XYC V t₁ - t₂) / (2 * q)) (γ_u / (2 * q)) := by
    rwa [abs_of_nonneg hks_nn] at hm
  let pVec : Fin (m + 1) → ℝ := fun j ↦
    randWeightedConformalPVal w V (fun i : Fin (n + 1) ↦ Z_cal i ω)
      (Z_testC j ω).1.1 (Z_testC j ω).2 (U j ω)
  have hp_diff (j : Fin (m + 1)) : |pVec j - X_inf j ω| ≤ δ := by
    dsimp only [pVec]; rw [randWeightedConformalPVal_def]
    exact le_csSup hδ_bdd ⟨V (Z_testC j ω).1.1 (Z_testC j ω).2, U j ω, hω_u j,
      w (Z_testC j ω).1.1, ⟨h.weight_nonneg _, hwM _⟩, rfl⟩
  have hemp_eq (s : ℝ) : empiricalCdf (fun j ↦ X_inf j ω) m s =
      ((m + 1 : ℕ) : ℝ)⁻¹ * ∑ j : Fin (m + 1), if X_inf j ω ≤ s then (1 : ℝ) else 0 := by
    rw [empiricalCdf_eq_empiricalCdfOfFintype, empiricalCdfOfFintype_apply, Fintype.card_fin]
    refine congrArg _ (Finset.sum_congr rfl fun j _ ↦ ?_)
    simp [Set.indicator_apply]
  have hm_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have h_lb : t₂ ≤ storeyBHThreshold q pVec := by
    refine le_storeyBHThreshold_of_le pVec ⟨ht₂_pos.le, ht₂_le1⟩ ?_
    have hemp_le_p : empiricalCdf (fun j ↦ X_inf j ω) m t₁ ≤
        ((m + 1 : ℕ) : ℝ)⁻¹ * ∑ j : Fin (m + 1), if pVec j ≤ t₂ then (1 : ℝ) else 0 := by
      rw [hemp_eq t₁]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) (by positivity)
      split_ifs with h1 h2
      · exact le_rfl
      · exfalso; exact h2 (by linarith [(abs_le.mp (hp_diff j)).2])
      · norm_num
      · exact le_rfl
    have hks_t₁ : cdf ν t₁ - ks ≤ empiricalCdf (fun j ↦ X_inf j ω) m t₁ := by
      have hd := le_csSup hks_bdd ⟨t₁, rfl⟩
      linarith [(abs_le.mp hd).1]
    rw [← asympPValCDF_eq_cdf Q Q_XYC hV t₁] at hks_t₁
    have hks_b1 : q * ks < (q * asympPValCDF Q Q_XYC V t₁ - t₂) / 2 := by
      have h1 : ks < (q * asympPValCDF Q Q_XYC V t₁ - t₂) / (2 * q) :=
        hks_lt.trans_le (min_le_left _ _)
      have hmul := mul_lt_mul_of_pos_left h1 hq.1
      rwa [show q * ((q * asympPValCDF Q Q_XYC V t₁ - t₂) / (2 * q)) =
        (q * asympPValCDF Q Q_XYC V t₁ - t₂) / 2 by field_simp [hq.1.ne']] at hmul
    have ht₂_le_avg : t₂ ≤ q * (((m + 1 : ℕ) : ℝ)⁻¹ *
        ∑ j : Fin (m + 1), if pVec j ≤ t₂ then (1 : ℝ) else 0) := by
      have h_step : asympPValCDF Q Q_XYC V t₁ - ks ≤
          ((m + 1 : ℕ) : ℝ)⁻¹ * ∑ j : Fin (m + 1), if pVec j ≤ t₂ then (1 : ℝ) else 0 :=
        hks_t₁.trans hemp_le_p
      nlinarith [hq.1]
    have hmul := mul_le_mul_of_nonneg_left ht₂_le_avg hm_pos.le
    rwa [← mul_assoc, mul_comm ((m + 1 : ℕ) : ℝ) q, mul_assoc,
      mul_inv_cancel_left₀ hm_pos.ne'] at hmul
  have h_ub : storeyBHThreshold q pVec ≤ t_star + ε₀ := by
    rw [storeyBHThreshold_def]
    have h0_mem : (0 : ℝ) ∈ {t : ℝ | t ∈ Set.Icc 0 1 ∧
        ((m + 1 : ℕ) : ℝ) * t ≤ q * ∑ j : Fin (m + 1), if pVec j ≤ t then (1 : ℝ) else 0} :=
      ⟨⟨le_rfl, zero_le_one⟩, by
        rw [mul_zero]
        exact mul_nonneg hq.1.le (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num)⟩
    refine csSup_le ⟨0, h0_mem⟩ fun t ht ↦ ?_
    by_contra hgt
    push Not at hgt
    have ht_up := h_upper t ⟨hgt.le, ht.1.2⟩
    have hp_le_emp : ((m + 1 : ℕ) : ℝ)⁻¹ * (∑ j : Fin (m + 1),
          if pVec j ≤ t then (1 : ℝ) else 0) ≤
        empiricalCdf (fun j ↦ X_inf j ω) m (t + δ_u) := by
      rw [hemp_eq (t + δ_u)]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) (by positivity)
      split_ifs with h1 h2
      · exact le_rfl
      · exfalso; exact h2 (by linarith [(abs_le.mp (hp_diff j)).1])
      · norm_num
      · exact le_rfl
    have hemp_le_cdf : empiricalCdf (fun j ↦ X_inf j ω) m (t + δ_u) ≤ cdf ν (t + δ_u) + ks := by
      have hd := le_csSup hks_bdd ⟨t + δ_u, rfl⟩
      linarith [(abs_le.mp hd).2]
    have ht_le_avg : t ≤ q * (((m + 1 : ℕ) : ℝ)⁻¹ *
        ∑ j : Fin (m + 1), if pVec j ≤ t then (1 : ℝ) else 0) := by
      have hmul := mul_le_mul_of_nonneg_left ht.2 (inv_nonneg.mpr hm_pos.le)
      rwa [inv_mul_cancel_left₀ hm_pos.ne', ← mul_assoc, mul_comm (((m + 1 : ℕ) : ℝ)⁻¹) q,
        mul_assoc] at hmul
    have hks_b2 : q * ks < γ_u / 2 := by
      have h1 : ks < γ_u / (2 * q) := hks_lt.trans_le (min_le_right _ _)
      have hmul := mul_lt_mul_of_pos_left h1 hq.1
      rwa [show q * (γ_u / (2 * q)) = γ_u / 2 by field_simp [hq.1.ne']] at hmul
    nlinarith [hq.1]
  rw [Real.dist_eq, abs_lt]
  have hε₀_le : ε₀ ≤ ε / 2 := min_le_left _ _
  exact ⟨by linarith, by linarith⟩

end StoreyThresholdConvergence

end Papers.arxiv_2307_09291
