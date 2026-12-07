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

public import Papers.arxiv_2307_09291.AsymptoticEquiv

import Mathlib.Probability.Independence.InfinitePi

/-!
# Proposition 3.4(ii): Joint Asymptotic Equivalence as `(m, n) → (∞, ∞)` and Witness

Formalization of Proposition 3.4(ii) (`\label{prop:asymp_equiv}`, `sec3_method.tex:246-253`,
`appendix.tex:1479-1625`), deterministic `weightedConformalPVal` & tie-inclusive equivalences
(`sec3_method.tex:70-101`), and a joint non-vacuity witness (`asymp_equiv_witness`).
-/

public section

open MeasureTheory ProbabilityTheory Filter Set Statistics
open scoped ENNReal Finset Topology

namespace Papers.arxiv_2307_09291

section Helpers

variable {𝒳 𝒴 Ω : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]

omit [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] in
private lemma rwPVal_sand {n : ℕ} {w : 𝒳 → ℝ} (hw : ∀ x, 0 ≤ w x) (V : 𝒳 → 𝒴 → ℝ)
    (Zc : Fin (n + 1) → 𝒳 × 𝒴) (x : 𝒳) (c : 𝒴) {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    randWeightedConformalPVal w V Zc x c u ∈ Set.Icc (0 : ℝ) 1 ∧
      weightedConformalPVal w V Zc x c ∈ Set.Icc (0 : ℝ) 1 ∧
      randWeightedConformalPVal w V Zc x c 0 ≤ randWeightedConformalPVal w V Zc x c u ∧
      randWeightedConformalPVal w V Zc x c u ≤ randWeightedConformalPVal w V Zc x c 1 ∧
      randWeightedConformalPVal w V Zc x c 0 ≤ weightedConformalPVal w V Zc x c ∧
      weightedConformalPVal w V Zc x c ≤ randWeightedConformalPVal w V Zc x c 1 := by
  have hw_c : ∀ i, 0 ≤ w (Zc i).1 := fun i ↦ hw (Zc i).1
  have hden : 0 ≤ (∑ i : Fin (n + 1), w (Zc i).1) + w x :=
    add_nonneg (Finset.sum_nonneg fun i _ ↦ hw_c i) (hw x)
  rw [randWeightedConformalPVal_def, randWeightedConformalPVal_def,
    randWeightedConformalPVal_def, weightedConformalPVal_def]
  have h01 : weightedPValFromScores (fun i ↦ w (Zc i).1) (fun i ↦ V (Zc i).1 (Zc i).2)
      (w x) (V x c) ≤ 1 :=
    (weightedPValFromScores_le_tieInclusivePValFromScores hw_c _ (hw x) _).trans
      (tieInclusivePValFromScores_le_one hw_c _ (hw x) _)
  have h0d : 0 ≤ weightedPValFromScores (fun i ↦ w (Zc i).1)
      (fun i ↦ V (Zc i).1 (Zc i).2) (w x) (V x c) := by
    rw [weightedPValFromScores_def]
    exact div_nonneg (add_nonneg (Finset.sum_nonneg fun i _ ↦ by
      by_cases hlt : V (Zc i).1 (Zc i).2 < V x c <;> simp [hlt, hw]) (hw x)) hden
  have h0r : randWeightedPValFromScores (fun i ↦ w (Zc i).1)
      (fun i ↦ V (Zc i).1 (Zc i).2) (w x) (V x c) 0 ≤
      weightedPValFromScores (fun i ↦ w (Zc i).1)
        (fun i ↦ V (Zc i).1 (Zc i).2) (w x) (V x c) := by
    rw [randWeightedPValFromScores_def, weightedPValFromScores_def]
    exact div_le_div_of_nonneg_right (by linarith [hw x]) hden
  have hr1 : weightedPValFromScores (fun i ↦ w (Zc i).1)
      (fun i ↦ V (Zc i).1 (Zc i).2) (w x) (V x c) ≤
      randWeightedPValFromScores (fun i ↦ w (Zc i).1)
        (fun i ↦ V (Zc i).1 (Zc i).2) (w x) (V x c) 1 := by
    rw [randWeightedPValFromScores_one_eq_tieInclusivePValFromScores]
    exact weightedPValFromScores_le_tieInclusivePValFromScores hw_c _ (hw x) _
  exact ⟨⟨randWeightedPValFromScores_nonneg hw_c _ (hw x) _ hu.1,
    randWeightedPValFromScores_le_one hw_c _ (hw x) _ hu.2⟩, ⟨h0d, h01⟩,
    randWeightedPValFromScores_mono_u hw_c _ (hw x) _ hu.1,
    randWeightedPValFromScores_mono_u hw_c _ (hw x) _ hu.2, h0r, hr1⟩

private lemma bdd_abs_sub_Icc {ι : Type*} (f g : ι → ℝ) (hf : ∀ i, f i ∈ Set.Icc (0 : ℝ) 1)
    (hg : ∀ i, g i ∈ Set.Icc (0 : ℝ) 1) : BddAbove (Set.range fun i ↦ |f i - g i|) :=
  ⟨2, by
    rintro _ ⟨i, rfl⟩
    exact abs_le.mpr ⟨by linarith [(hf i).1, (hg i).2], by linarith [(hf i).2, (hg i).1]⟩⟩

private lemma symmDiff_div_m_lt {m : ℕ} (t_star η ε G_hi G_lo : ℝ)
    (p₁ p₂ s₁ s₂ p_inf : Fin (m + 1) → ℝ) (hη : 0 < η)
    (h1 : ∀ j, |p₁ j - p_inf j| ≤ η / 2) (h2 : ∀ j, |p₂ j - p_inf j| ≤ η / 2)
    (hs1 : ∀ j, |s₁ j - t_star| ≤ η / 2) (hs2 : ∀ j, |s₂ j - t_star| ≤ η / 2)
    (A B : Finset (Fin (m + 1))) (hA : ∀ j, j ∈ A ↔ p₁ j ≤ s₁ j) (hB : ∀ j, j ∈ B ↔ p₂ j ≤ s₂ j)
    (hks1 : ((m + 1 : ℕ) : ℝ)⁻¹ * (∑ j : Fin (m + 1), if p_inf j ≤ t_star + η then (1 : ℝ)
      else 0) - G_hi < ε / 8)
    (hks2 : G_lo - ((m + 1 : ℕ) : ℝ)⁻¹ * (∑ j : Fin (m + 1), if p_inf j ≤ t_star - 2 * η then
      (1 : ℝ) else 0) < ε / 8) (hG : G_hi - G_lo < ε / 4) :
    (#(symmDiff A B) : ℝ) / ((m + 1 : ℕ) : ℝ) < ε := by
  have h_eq : (#(symmDiff A B) : ℝ) =
      ∑ j : Fin (m + 1), if j ∈ symmDiff A B then (1 : ℝ) else 0 := by
    rw [Finset.sum_boole]
    exact congrArg Nat.cast (Finset.card_bij (fun j _ ↦ j) (fun _ hj ↦ by simpa using hj)
      (fun _ _ _ _ h ↦ h) (fun j hj ↦ ⟨j, by simpa using hj, rfl⟩))
  have h_le_ind : (#(symmDiff A B) : ℝ) ≤ 2 * ∑ j : Fin (m + 1),
      if t_star - η ≤ p_inf j ∧ p_inf j ≤ t_star + η then (1 : ℝ) else 0 := by
    rw [h_eq, Finset.mul_sum]; refine Finset.sum_le_sum fun j _ ↦ ?_
    have := abs_le.mp (h1 j); have := abs_le.mp (h2 j)
    have := abs_le.mp (hs1 j); have := abs_le.mp (hs2 j)
    by_cases ha : j ∈ A <;> by_cases hb : j ∈ B
    · simp [Finset.mem_symmDiff, ha, hb]; split_ifs <;> norm_num
    · have := (hA j).mp ha; have := mt (hB j).mpr hb
      simp [Finset.mem_symmDiff, ha, hb, show t_star - η ≤ p_inf j ∧ p_inf j ≤ t_star + η from
        ⟨by linarith, by linarith⟩]
    · have := mt (hA j).mpr ha; have := (hB j).mp hb
      simp [Finset.mem_symmDiff, ha, hb, show t_star - η ≤ p_inf j ∧ p_inf j ≤ t_star + η from
        ⟨by linarith, by linarith⟩]
    · simp [Finset.mem_symmDiff, ha, hb]; split_ifs <;> norm_num
  have h_band : ((m + 1 : ℕ) : ℝ)⁻¹ * (∑ j : Fin (m + 1),
      if t_star - η ≤ p_inf j ∧ p_inf j ≤ t_star + η then (1 : ℝ) else 0) ≤
      ((m + 1 : ℕ) : ℝ)⁻¹ * (∑ j : Fin (m + 1), if p_inf j ≤ t_star + η then (1 : ℝ) else 0) -
        ((m + 1 : ℕ) : ℝ)⁻¹ * (∑ j : Fin (m + 1), if p_inf j ≤ t_star - 2 * η then (1 : ℝ)
          else 0) := by
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) (by positivity)
    by_cases hbd : t_star - η ≤ p_inf j ∧ p_inf j ≤ t_star + η
    · have h_nlo : ¬ p_inf j ≤ t_star - 2 * η := by linarith
      simp [hbd, h_nlo]
    · simp only [ite_eq_right_iff.mpr fun h ↦ absurd h hbd]
      split_ifs with h_hi h_lo h_lo
      · norm_num
      · norm_num
      · exact absurd (by linarith : p_inf j ≤ t_star + η) h_hi
      · norm_num
  rw [div_eq_inv_mul]
  have hm1 := mul_le_mul_of_nonneg_left h_le_ind (by positivity : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ)⁻¹)
  linarith

private lemma abs_sub_card_le_symmDiff {m : ℕ} (A B : Finset (Fin m)) :
    |(#A : ℝ) - (#B : ℝ)| ≤ (#(symmDiff A B) : ℝ) := by
  have hA : (#A : ℝ) = (#(A \ B) : ℝ) + (#(A ∩ B) : ℝ) := by
    exact_mod_cast (Finset.card_sdiff_add_card_inter A B).symm
  have hB : (#B : ℝ) = (#(B \ A) : ℝ) + (#(A ∩ B) : ℝ) := by
    rw [Finset.inter_comm]; exact_mod_cast (Finset.card_sdiff_add_card_inter B A).symm
  have hS : (#(symmDiff A B) : ℝ) = (#(A \ B) : ℝ) + (#(B \ A) : ℝ) := by
    rw [symmDiff_def]; exact_mod_cast Finset.card_union_of_disjoint disjoint_sdiff_sdiff
  rw [hA, hB, hS, abs_le]
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) #(A \ B), Nat.cast_nonneg (α := ℝ) #(B \ A)]

private lemma tendsto_div_of_symmDiff_m {A B : (mn : ℕ × ℕ) → Finset (Fin (mn.1 + 1))} {G : ℝ}
    (hsd : Tendsto (fun mn ↦ (#(symmDiff (A mn) (B mn)) : ℝ) / ((mn.1 + 1 : ℕ) : ℝ))
      (atTop ×ˢ atTop) (𝓝 0))
    (hA : Tendsto (fun mn ↦ (#(A mn) : ℝ) / ((mn.1 + 1 : ℕ) : ℝ)) (atTop ×ˢ atTop) (𝓝 G)) :
    Tendsto (fun mn ↦ (#(B mn) : ℝ) / ((mn.1 + 1 : ℕ) : ℝ)) (atTop ×ˢ atTop) (𝓝 G) := by
  have hdiff : Tendsto (fun mn ↦ ((#(B mn) : ℝ) - (#(A mn) : ℝ)) / ((mn.1 + 1 : ℕ) : ℝ))
      (atTop ×ˢ atTop) (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le
      (by simpa only [← neg_div, neg_zero] using hsd.neg) hsd
      (fun mn ↦ div_le_div_of_nonneg_right (by
        have h1 := (abs_le.mp (abs_sub_card_le_symmDiff (B mn) (A mn))).1
        rwa [symmDiff_comm] at h1) (by positivity))
      (fun mn ↦ div_le_div_of_nonneg_right (by
        have h2 := (abs_le.mp (abs_sub_card_le_symmDiff (B mn) (A mn))).2
        rwa [symmDiff_comm] at h2) (by positivity))
  have hadd := hA.add hdiff; rw [add_zero] at hadd
  exact hadd.congr fun mn ↦ by
    have hm : ((mn.1 + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [hm]; ring

private lemma tendsto_symmDiff_div_both {A B : (mn : ℕ × ℕ) → Finset (Fin (mn.1 + 1))} {G : ℝ}
    (hG : 0 < G)
    (hsd : Tendsto (fun mn ↦ (#(symmDiff (A mn) (B mn)) : ℝ) / ((mn.1 + 1 : ℕ) : ℝ))
      (atTop ×ˢ atTop) (𝓝 0))
    (hA : Tendsto (fun mn ↦ (#(A mn) : ℝ) / ((mn.1 + 1 : ℕ) : ℝ)) (atTop ×ˢ atTop) (𝓝 G))
    (hB : Tendsto (fun mn ↦ (#(B mn) : ℝ) / ((mn.1 + 1 : ℕ) : ℝ)) (atTop ×ˢ atTop) (𝓝 G)) :
    Tendsto (fun mn ↦ (#(symmDiff (A mn) (B mn)) : ℝ) / (#(A mn) : ℝ)) (atTop ×ˢ atTop) (𝓝 0) ∧
      Tendsto (fun mn ↦ (#(symmDiff (A mn) (B mn)) : ℝ) / (#(B mn) : ℝ))
        (atTop ×ˢ atTop) (𝓝 0) :=
  ⟨by have hd := hsd.div hA hG.ne'; rw [zero_div] at hd
      exact hd.congr fun mn ↦ div_div_div_cancel_right₀ (by positivity : ((mn.1 + 1 : ℕ) : ℝ) ≠ 0)
        _ _,
   by have hd := hsd.div hB hG.ne'; rw [zero_div] at hd
      exact hd.congr fun mn ↦ div_div_div_cancel_right₀ (by positivity : ((mn.1 + 1 : ℕ) : ℝ) ≠ 0)
        _ _⟩

private lemma storeyBHThreshold_anti {m : ℕ} {q : ℝ} (hq : q ∈ Set.Ioc (0 : ℝ) 1)
    {p₁ p₂ : Fin m → ℝ} (hp : ∀ j, p₁ j ≤ p₂ j) :
    storeyBHThreshold q p₂ ≤ storeyBHThreshold q p₁ := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [storeyBHThreshold_def]
  · rw [storeyBHThreshold_eq_bhThreshold_bhCount hm hq p₂,
      storeyBHThreshold_eq_bhThreshold_bhCount hm hq p₁]
    exact monotone_bhThreshold (Fin m) hq.1.le (bhCount_anti_pvalues q hp)

variable [MeasurableSpace Ω]

private lemma tendsto_prob_ae_prod_one {μ : Measure Ω} [IsProbabilityMeasure μ]
    {E : ℕ × ℕ → Set Ω} (hE_meas : ∀ mn, MeasurableSet (E mn))
    (hE_ev : ∀ᵐ ω ∂μ, ∀ᶠ mn : ℕ × ℕ in atTop ×ˢ atTop, ω ∈ E mn) :
    Tendsto (fun mn : ℕ × ℕ ↦ μ.real (E mn)) (atTop ×ˢ atTop) (𝓝 1) := by
  let Tail (N : ℕ) : Set Ω := ⋂ m ≥ N, ⋂ n ≥ N, E (m, n)
  have hTail_meas (N : ℕ) : MeasurableSet (Tail N) := MeasurableSet.iInter fun _ ↦
    MeasurableSet.iInter fun _ ↦ MeasurableSet.iInter fun _ ↦
      MeasurableSet.iInter fun _ ↦ hE_meas _
  have hTail_mono : Monotone Tail := fun _ _ hN _ hω ↦ mem_iInter₂.mpr fun m hm ↦
    mem_iInter₂.mpr fun n hn ↦ mem_iInter₂.mp (mem_iInter₂.mp hω m (hN.trans hm)) n (hN.trans hn)
  have hUnion : ∀ᵐ ω ∂μ, ω ∈ ⋃ N : ℕ, Tail N := hE_ev.mono fun ω hω ↦ by
    rw [Filter.eventually_prod_iff] at hω; obtain ⟨_, hs, _, ht, hst⟩ := hω
    obtain ⟨N₁, hN₁⟩ := Filter.mem_atTop_sets.mp hs
    obtain ⟨N₂, hN₂⟩ := Filter.mem_atTop_sets.mp ht
    exact mem_iUnion.mpr ⟨max N₁ N₂, mem_iInter₂.mpr fun m hm ↦ mem_iInter₂.mpr fun n hn ↦
      hst (hN₁ m ((le_max_left _ _).trans hm)) (hN₂ n ((le_max_right _ _).trans hn))⟩
  have h_univ : μ (⋃ N, Tail N) = 1 :=
    (prob_compl_eq_zero_iff (MeasurableSet.iUnion hTail_meas)).mp (ae_iff.mp hUnion)
  have ht : Tendsto (fun N : ℕ ↦ (μ (Tail N)).toReal) atTop (𝓝 1) := by
    have h0 := (ENNReal.tendsto_toReal (by rw [h_univ]; norm_num)).comp
      (tendsto_measure_iUnion_atTop hTail_mono)
    rw [h_univ, ENNReal.toReal_one] at h0; exact h0
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨N, hN⟩ := Filter.mem_atTop_sets.mp (ht.eventually (Metric.ball_mem_nhds 1 hε))
  rw [Filter.eventually_prod_iff]
  refine ⟨_, Filter.Ici_mem_atTop N, _, Filter.Ici_mem_atTop N, fun {m} hm {n} hn ↦ ?_⟩
  have h1 : |μ.real (Tail N) - 1| < ε := by simpa [Real.dist_eq, Measure.real] using hN N le_rfl
  rw [Real.dist_eq]
  have hge : μ.real (Tail N) ≤ μ.real (E (m, n)) :=
    measureReal_mono fun _ hω ↦ mem_iInter₂.mp (mem_iInter₂.mp hω m hm) n hn
  have hle1 : μ.real (E (m, n)) ≤ 1 := measureReal_le_one
  exact abs_lt.mpr ⟨by linarith [(abs_lt.mp h1).1], by linarith⟩

private lemma measurable_rwPVal_const {n : ℕ} {w : 𝒳 → ℝ} (hw : Measurable w)
    {V : 𝒳 → 𝒴 → ℝ} (hV : Measurable (Function.uncurry V)) {Z_cal : ℕ → Ω → 𝒳 × 𝒴}
    (hZ : ∀ i, Measurable (Z_cal i)) {X_testC : ℕ → Ω → 𝒳 × 𝒴} (hX : ∀ l, Measurable (X_testC l))
    (j : ℕ) (u : ℝ) : Measurable fun ω ↦ randWeightedConformalPVal w V
      (fun i : Fin (n + 1) ↦ Z_cal i ω) (X_testC j ω).1 (X_testC j ω).2 u := by
  have hc : (fun ω ↦ randWeightedConformalPVal w V (fun i : Fin (n + 1) ↦ Z_cal i ω)
      (X_testC j ω).1 (X_testC j ω).2 u) = fun ω ↦
      ((∑ i : Fin (n + 1), if V (Z_cal i ω).1 (Z_cal i ω).2 < V (X_testC j ω).1 (X_testC j ω).2
        then w (Z_cal i ω).1 else (0 : ℝ)) + (w (X_testC j ω).1 + ∑ i : Fin (n + 1),
        if V (Z_cal i ω).1 (Z_cal i ω).2 = V (X_testC j ω).1 (X_testC j ω).2 then w (Z_cal i ω).1
        else (0 : ℝ)) * u) / ((∑ i : Fin (n + 1), w (Z_cal i ω).1) + w (X_testC j ω).1) :=
    funext fun ω ↦ by rw [randWeightedConformalPVal_def, randWeightedPValFromScores_def]
  rw [hc]
  have h_wx : Measurable fun ω ↦ w (X_testC j ω).1 := hw.comp (measurable_fst.comp (hX j))
  have h_lt : Measurable fun ω ↦ ∑ i : Fin (n + 1),
      if V (Z_cal i ω).1 (Z_cal i ω).2 < V (X_testC j ω).1 (X_testC j ω).2 then w (Z_cal i ω).1
      else (0 : ℝ) :=
    Finset.measurable_fun_sum _ fun i _ ↦ Measurable.ite
      (measurableSet_lt (hV.comp (hZ i)) (hV.comp (hX j))) (hw.comp (measurable_fst.comp (hZ i)))
      measurable_const
  have h_eq : Measurable fun ω ↦ ∑ i : Fin (n + 1),
      if V (Z_cal i ω).1 (Z_cal i ω).2 = V (X_testC j ω).1 (X_testC j ω).2 then w (Z_cal i ω).1
      else (0 : ℝ) :=
    Finset.measurable_fun_sum _ fun i _ ↦ Measurable.ite
      (measurableSet_eq_fun (hV.comp (hZ i)) (hV.comp (hX j)))
      (hw.comp (measurable_fst.comp (hZ i))) measurable_const
  have h_sw : Measurable fun ω ↦ ∑ i : Fin (n + 1), w (Z_cal i ω).1 :=
    Finset.measurable_fun_sum _ fun i _ ↦ hw.comp (measurable_fst.comp (hZ i))
  exact (h_lt.add ((h_wx.add h_eq).mul measurable_const)).div (h_sw.add h_wx)

private lemma tendstoInMeasure_div_sandwich {μ : Measure Ω} [IsProbabilityMeasure μ]
    (A B_lo B_hi B : (mn : ℕ × ℕ) → Ω → Finset (Fin (mn.1 + 1)))
    (C : (mn : ℕ × ℕ) → Ω × ℝ → Finset (Fin (mn.1 + 1))) {G_star : ℝ} (hG_pos : 0 < G_star)
    (hA_m : ∀ mn, Measurable (A mn)) (hBlo_m : ∀ mn, Measurable (B_lo mn))
    (hBhi_m : ∀ mn, Measurable (B_hi mn))
    (hSub_ae : ∀ᵐ ω ∂μ, ∀ mn, B_lo mn ω ⊆ B mn ω ∧ B mn ω ⊆ B_hi mn ω)
    (him : TendstoInMeasure (μ.prod unitIntervalMeasure)
      (fun mn (p : Ω × ℝ) ↦ (#(symmDiff (A mn p.1) (C mn p)) : ℝ) / (#(A mn p.1) : ℝ))
      (atTop ×ˢ atTop) 0)
    (hA_div : ∀ᵐ ω ∂μ, Tendsto (fun mn ↦ (#(A mn ω) : ℝ) / ((mn.1 + 1 : ℕ) : ℝ))
      (atTop ×ˢ atTop) (𝓝 G_star))
    (hBlo_div : ∀ᵐ ω ∂μ, Tendsto (fun mn ↦ (#(B_lo mn ω) : ℝ) / ((mn.1 + 1 : ℕ) : ℝ))
      (atTop ×ˢ atTop) (𝓝 G_star))
    (hsd_lo : ∀ᵐ ω ∂μ, Tendsto (fun mn ↦ (#(symmDiff (A mn ω) (B_lo mn ω)) : ℝ) /
      ((mn.1 + 1 : ℕ) : ℝ)) (atTop ×ˢ atTop) (𝓝 0))
    (hsd_hi : ∀ᵐ ω ∂μ, Tendsto (fun mn ↦ (#(symmDiff (A mn ω) (B_hi mn ω)) : ℝ) /
      ((mn.1 + 1 : ℕ) : ℝ)) (atTop ×ˢ atTop) (𝓝 0)) :
    TendstoInMeasure (μ.prod unitIntervalMeasure)
      (fun mn (p : Ω × ℝ) ↦ (#(symmDiff (B mn p.1) (C mn p)) : ℝ) / (#(B mn p.1) : ℝ))
      (atTop ×ˢ atTop) 0 := by
  have : IsProbabilityMeasure unitIntervalMeasure := isProbabilityMeasure_unitIntervalMeasure
  let μ' := μ.prod unitIntervalMeasure; have : IsProbabilityMeasure μ' := inferInstance
  rw [tendstoInMeasure_iff_measureReal_dist] at him ⊢; intro ε hε
  rw [Metric.tendsto_nhds]; intro η hη
  have h1 := (Metric.tendsto_nhds.mp (him (ε / 4) (by positivity))) (η / 2) (by positivity)
  let Good (mn : ℕ × ℕ) : Set Ω :=
    {ω | (1 / 2 : ℝ) * G_star ≤ (#(A mn ω) : ℝ) / ((mn.1 + 1 : ℕ) : ℝ) ∧
      (#(A mn ω) : ℝ) / ((mn.1 + 1 : ℕ) : ℝ) ≤ (3 / 2 : ℝ) * G_star ∧
      (3 / 4 : ℝ) * G_star ≤ (#(B_lo mn ω) : ℝ) / ((mn.1 + 1 : ℕ) : ℝ) ∧
      (#(symmDiff (A mn ω) (B_lo mn ω)) : ℝ) / ((mn.1 + 1 : ℕ) : ℝ) ≤ ε / 8 * G_star ∧
      (#(symmDiff (A mn ω) (B_hi mn ω)) : ℝ) / ((mn.1 + 1 : ℕ) : ℝ) ≤ ε / 8 * G_star}
  have hG_meas (mn : ℕ × ℕ) : MeasurableSet (Good mn) := by
    have hcd {f : Ω → Finset (Fin (mn.1 + 1))} (hf : Measurable f) :
        Measurable fun ω ↦ (#(f ω) : ℝ) / ((mn.1 + 1 : ℕ) : ℝ) :=
      ((Measurable.of_discrete (f := fun S : Finset (Fin (mn.1 + 1)) ↦ (#S : ℝ))).comp
        hf).div_const _
    have hsd {f g : Ω → Finset (Fin (mn.1 + 1))} (hf : Measurable f) (hg : Measurable g) :
        Measurable fun ω ↦ (#(symmDiff (f ω) (g ω)) : ℝ) / ((mn.1 + 1 : ℕ) : ℝ) :=
      ((Measurable.of_discrete (f := fun S : Finset (Fin (mn.1 + 1)) ↦ (#S : ℝ))).comp
        ((Measurable.of_discrete (f := fun p : Finset (Fin (mn.1 + 1)) ×
          Finset (Fin (mn.1 + 1)) ↦ symmDiff p.1 p.2)).comp (hf.prodMk hg))).div_const _
    exact (measurableSet_le measurable_const (hcd (hA_m mn))).inter
      ((measurableSet_le (hcd (hA_m mn)) measurable_const).inter
      ((measurableSet_le measurable_const (hcd (hBlo_m mn))).inter
      ((measurableSet_le (hsd (hA_m mn) (hBlo_m mn)) measurable_const).inter
      (measurableSet_le (hsd (hA_m mn) (hBhi_m mn)) measurable_const))))
  have hG_ev : ∀ᵐ ω ∂μ, ∀ᶠ mn : ℕ × ℕ in atTop ×ˢ atTop, ω ∈ Good mn := by
    filter_upwards [hA_div, hBlo_div, hsd_lo, hsd_hi] with ω hA hBl h0 h1'
    refine ((hA.eventually (Metric.ball_mem_nhds _ (half_pos hG_pos))).and
      ((hBl.eventually (Metric.ball_mem_nhds _ (by positivity : 0 < G_star / 4))).and
      ((h0.eventually (Metric.ball_mem_nhds 0 (by positivity : 0 < ε / 8 * G_star))).and
      (h1'.eventually (Metric.ball_mem_nhds 0 (by positivity : 0 < ε / 8 * G_star)))))).mono
      fun mn ⟨ha, hb, hc, hd⟩ ↦ ?_
    rw [Real.dist_eq, sub_zero] at hc hd; rw [Real.dist_eq] at ha hb
    exact ⟨by linarith [(abs_lt.mp ha).1], by linarith [(abs_lt.mp ha).2],
      by linarith [(abs_lt.mp hb).1], (le_abs_self _).trans hc.le, (le_abs_self _).trans hd.le⟩
  refine (h1.and ((tendsto_prob_ae_prod_one hG_meas hG_ev).eventually
    (Metric.ball_mem_nhds 1 (half_pos hη)))).mono fun mn ⟨hm1, hm2⟩ ↦ ?_
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at hm1 ⊢; rw [Real.dist_eq] at hm2
  let B1 : Set (Ω × ℝ) := {p | ε / 4 ≤ dist ((#(symmDiff (A mn p.1) (C mn p)) : ℝ) /
    (#(A mn p.1) : ℝ)) 0}
  let B2 : Set (Ω × ℝ) := Prod.fst ⁻¹' (Good mn)ᶜ
  let NullSub : Set (Ω × ℝ) := {p | ¬ ∀ mn, B_lo mn p.1 ⊆ B mn p.1 ∧ B mn p.1 ⊆ B_hi mn p.1}
  have hNull : μ' NullSub = 0 :=
    (measurePreserving_fst (μ := μ) (ν := unitIntervalMeasure)).quasiMeasurePreserving.ae hSub_ae
  have hB2_lt : μ'.real B2 < η / 2 := by
    have hf : μ'.real B2 = μ.real (Good mn)ᶜ := by
      rw [← map_measureReal_apply measurable_fst (hG_meas mn).compl, Measure.map_fst_prod,
        measure_univ, one_smul]
    rw [hf, measureReal_compl (hG_meas mn), probReal_univ]; linarith [(abs_lt.mp hm2).1]
  have hsub : {p : Ω × ℝ | ε ≤ dist ((#(symmDiff (B mn p.1) (C mn p)) : ℝ) /
      (#(B mn p.1) : ℝ)) 0} ⊆ B1 ∪ (B2 ∪ NullSub) := fun ⟨ω, ξ₀⟩ hp ↦ by
    by_cases h1b : (ω, ξ₀) ∈ B1; · exact Or.inl h1b
    by_cases hSubω : ∀ mn, B_lo mn ω ⊆ B mn ω ∧ B mn ω ⊆ B_hi mn ω
    · by_cases hg : ω ∈ Good mn
      · exfalso
        have h1b' : dist ((#(symmDiff (A mn ω) (C mn (ω, ξ₀))) : ℝ) / (#(A mn ω) : ℝ)) 0 < ε / 4 :=
          lt_of_not_ge (by simpa [B1] using h1b)
        obtain ⟨hA_lb, hA_ub, hBl_lb, hsd0, hsd1⟩ := hg
        have hm_pos : (0 : ℝ) < ((mn.1 + 1 : ℕ) : ℝ) := by positivity
        rw [le_div_iff₀ hm_pos] at hA_lb hBl_lb; rw [div_le_iff₀ hm_pos] at hA_ub hsd0 hsd1
        have hB_lb : 3 / 4 * G_star * ((mn.1 + 1 : ℕ) : ℝ) ≤ (#(B mn ω) : ℝ) :=
          hBl_lb.trans (by exact_mod_cast Finset.card_le_card (hSubω mn).1)
        have hA_pos : 0 < (#(A mn ω) : ℝ) := by nlinarith
        have hB_pos : 0 < (#(B mn ω) : ℝ) := by nlinarith
        have hAB_le : (#(symmDiff (A mn ω) (B mn ω)) : ℝ) ≤
            (#(symmDiff (A mn ω) (B_lo mn ω)) : ℝ) + (#(symmDiff (A mn ω) (B_hi mn ω)) : ℝ) := by
          have hle : #(symmDiff (A mn ω) (B mn ω)) ≤
              #(symmDiff (A mn ω) (B_lo mn ω) ∪ symmDiff (A mn ω) (B_hi mn ω)) :=
            Finset.card_le_card fun j hj ↦ by
              rw [Finset.mem_symmDiff] at hj
              rw [Finset.mem_union, Finset.mem_symmDiff, Finset.mem_symmDiff]
              rcases hj with ⟨hja, hjb⟩ | ⟨hjb, hja⟩
              · exact Or.inl (Or.inl ⟨hja, fun hlo ↦ hjb ((hSubω mn).1 hlo)⟩)
              · exact Or.inr (Or.inr ⟨(hSubω mn).2 hjb, hja⟩)
          exact_mod_cast hle.trans (Finset.card_union_le _ _)
        have h_tri : (#(symmDiff (B mn ω) (C mn (ω, ξ₀))) : ℝ) ≤
            (#(symmDiff (A mn ω) (B mn ω)) : ℝ) + (#(symmDiff (A mn ω) (C mn (ω, ξ₀))) : ℝ) := by
          have hs := symmDiff_triangle (B mn ω) (A mn ω) (C mn (ω, ξ₀))
          rw [symmDiff_comm (B mn ω) (A mn ω)] at hs
          exact_mod_cast (Finset.card_le_card hs).trans (Finset.card_union_le _ _)
        have h_goal : ε ≤ (#(symmDiff (B mn ω) (C mn (ω, ξ₀))) : ℝ) / (#(B mn ω) : ℝ) := by
          have h0 : ε ≤ dist ((#(symmDiff (B mn ω) (C mn (ω, ξ₀))) : ℝ) / (#(B mn ω) : ℝ)) 0 := hp
          rwa [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _)
            (Nat.cast_nonneg _))] at h0
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _)
          (Nat.cast_nonneg _))] at h1b'
        rw [le_div_iff₀ hB_pos] at h_goal; rw [div_lt_iff₀ hA_pos] at h1b'; nlinarith
      · exact Or.inr (Or.inl hg)
    · exact Or.inr (Or.inr hSubω)
  have hm_u : μ'.real (B2 ∪ NullSub) ≤ μ'.real B2 := by
    rw [Measure.real, Measure.real]
    exact ENNReal.toReal_mono (measure_ne_top _ _) ((measure_union_le B2 NullSub).trans (by
      rw [hNull, add_zero]))
  have hm1_eq : μ'.real B1 < η / 2 := by simpa [B1, μ'] using hm1
  exact (measureReal_mono hsub).trans_lt
    ((measureReal_union_le B1 (B2 ∪ NullSub)).trans_lt (by linarith))

end Helpers

/-! ### Section 2: Proposition 3.4(ii) (`\label{prop:asymp_equiv}`, `m, n → ∞`) -/

section JointProposition34

variable {𝒳 𝒴 Ω : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [MeasurableSpace Ω]

/-- **Proposition 3.4(ii), step 1 (`appendix.tex:1493-1516`)**:
`(#(ℛ^{(1)} ∆ ℛ_BH) : ℝ) / (m + 1 : ℝ) → 0` almost surely along `atTop ×ˢ atTop`. -/
theorem tendsto_card_symmDiff_firstStep_bh_div_m_ae
    {μ : Measure Ω} [IsProbabilityMeasure μ] {P Q Q_XC : Measure (𝒳 × 𝒴)} {w : 𝒳 → ℝ}
    (h : IsCovariateShift P Q w) {M : ℝ} (hM : 0 < M) (hwM : ∀ x, w x ≤ M) {V : 𝒳 → 𝒴 → ℝ}
    (hV : Measurable (Function.uncurry V)) [NullSingletonClass (Q.map (Function.uncurry V))]
    {Z_cal : ℕ → Ω → 𝒳 × 𝒴} (hZ_cal : ∀ i, Measurable (Z_cal i)) (hZ_map : ∀ i, μ.map (Z_cal i) = P)
    (hZ_indep : Pairwise fun i j ↦ IndepFun (Z_cal i) (Z_cal j) μ) {X_testC : ℕ → Ω → 𝒳 × 𝒴}
    (hX_meas : ∀ l, Measurable (X_testC l)) (hX_map : ∀ l, μ.map (X_testC l) = Q_XC)
    (hX_indep : Pairwise fun l r ↦ IndepFun (X_testC l) (X_testC r) μ) {U : ℕ → Ω → ℝ}
    (hU : ∀ᵐ ω ∂μ, ∀ j : ℕ, U j ω ∈ Set.Icc (0 : ℝ) 1) {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1)
    (hex : ∃ t' ∈ Set.Ioc (0 : ℝ) 1, asympNoTieBHRatio Q Q_XC V t' < ENNReal.ofReal q)
    (hleft : ∀ ε > 0, ∃ t ∈ Set.Ioo (asympNoTieBHThreshold Q Q_XC V q - ε)
      (asympNoTieBHThreshold Q Q_XC V q), asympNoTieBHRatio Q Q_XC V t < ENNReal.ofReal q) :
    ∀ᵐ ω ∂μ, Tendsto (fun mn : ℕ × ℕ ↦
        let R1 := wcsAlgFirstStepSet q w V (fun i : Fin (mn.2 + 1) ↦ Z_cal i ω)
          (fun j : Fin (mn.1 + 1) ↦ (X_testC j ω).1) (fun j ↦ (X_testC j ω).2)
        let R_BH := bhRejectionSet q fun j : Fin (mn.1 + 1) ↦ randWeightedConformalPVal w V
          (fun i : Fin (mn.2 + 1) ↦ Z_cal i ω) (X_testC j ω).1 (X_testC j ω).2 (U j ω)
        (#(symmDiff R1 R_BH) : ℝ) / ((mn.1 + 1 : ℕ) : ℝ)) (atTop ×ˢ atTop) (𝓝 0) := by
  have : IsProbabilityMeasure Q_XC :=
    ⟨by rw [← hX_map 0, Measure.map_apply (hX_meas 0) MeasurableSet.univ]; simp⟩
  set t_star := asympNoTieBHThreshold Q Q_XC V q
  obtain ⟨hatom, _, ht0, ht1⟩ :=
    asympNoTiePValLaw_singleton_threshold_eq_zero Q Q_XC hV hq hex hleft
  have hcont : ContinuousAt (asympNoTiePValCDF Q Q_XC V) t_star := by
    have := isProbabilityMeasure_asympNoTiePValLaw Q Q_XC hV
    have hsing : (asympNoTiePValLaw Q Q_XC V).real {t_star} = 0 := by
      rw [asympNoTiePValLaw_def, map_measureReal_apply (measurable_cdf_comp_score Q hV)
        (measurableSet_singleton t_star)]; exact hatom
    rw [show asympNoTiePValCDF Q Q_XC V = cdf (asympNoTiePValLaw Q Q_XC V) from
      funext (asympNoTiePValCDF_eq_cdf Q Q_XC hV)]
    exact (Measure.continuousAt_cdf_iff (asympNoTiePValLaw Q Q_XC V) t_star).mpr
      ((measureReal_eq_zero_iff (measure_ne_top _ {t_star})).mp hsing)
  filter_upwards [tendsto_sSup_weightedConformalPVal_indexed_ae h hZ_cal hZ_map hZ_indep hV hM hwM
      (fun j ω ↦ (X_testC j ω).1) (fun j ω ↦ (X_testC j ω).2),
    tendsto_sSup_randWeightedConformalPVal_indexed_ae h hZ_cal hZ_map hZ_indep hV hM hwM
      (fun j ω ↦ (X_testC j ω).1) (fun j ω ↦ (X_testC j ω).2) hU,
    tendsto_storeyBHThreshold_rand_ae h hM hwM hV hZ_cal hZ_map hZ_indep hX_meas hX_map hX_indep hU
      hq hex hleft,
    tendsto_sSup_wcsLOOCount_div_ae h hM hwM hV hZ_cal hZ_map hZ_indep hX_meas hX_map hX_indep
      hq hex hleft, tendsto_sSup_empCDF_asympNoTie_ae Q hV hX_meas hX_map hX_indep, hU]
    with ω hp_det hp_rand htau ⟨_, h_loo_thr⟩ hgc hUω
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨η₀, hη₀_pos, hη₀⟩ := Metric.continuousAt_iff.mp hcont (ε / 8) (by positivity)
  set η := η₀ / 3; have hη_pos : 0 < η := by positivity
  have hG_diff : asympNoTiePValCDF Q Q_XC V (t_star + η) -
      asympNoTiePValCDF Q Q_XC V (t_star - 2 * η) < ε / 4 := by
    have hη_eq : η = η₀ / 3 := rfl
    have h1 := hη₀ (show dist (t_star + η) t_star < η₀ by
      rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hη_pos, hη_eq]; linarith)
    have h2 := hη₀ (show dist (t_star - 2 * η) t_star < η₀ by
      rw [Real.dist_eq, show t_star - 2 * η - t_star = -(2 * η) by ring, abs_neg,
        abs_of_pos (by positivity : 0 < 2 * η), hη_eq]; linarith)
    rw [Real.dist_eq] at h1 h2; linarith [(abs_lt.mp h1).2, (abs_lt.mp h2).1]
  have hev := ((hgc.eventually (Metric.ball_mem_nhds 0 (by positivity : 0 < ε / 8))).prod_mk
      ((hp_det.eventually (Metric.ball_mem_nhds 0 (by positivity : 0 < η / 2))).and
        (hp_rand.eventually (Metric.ball_mem_nhds 0 (by positivity : 0 < η / 2))))).and
    ((htau.eventually (Metric.ball_mem_nhds t_star (by positivity : 0 < η / 2))).and
      (h_loo_thr.eventually (Metric.ball_mem_nhds 0 (by positivity : 0 < η / 2))))
  refine hev.mono fun mn ⟨⟨hm, ⟨hn1, hn2⟩⟩, ⟨hmn1, hmn2⟩⟩ ↦ ?_
  rw [Real.dist_eq, sub_zero] at hm hn1 hn2 hmn2 ⊢; rw [Real.dist_eq] at hmn1
  set m := mn.1; set n := mn.2; have hm_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  let p_det : Fin (m + 1) → ℝ := fun j ↦
    weightedConformalPVal w V (fun i : Fin (n + 1) ↦ Z_cal i ω) (X_testC j ω).1 (X_testC j ω).2
  let p_rand : Fin (m + 1) → ℝ := fun j ↦ randWeightedConformalPVal w V
    (fun i : Fin (n + 1) ↦ Z_cal i ω) (X_testC j ω).1 (X_testC j ω).2 (U j ω)
  let p_inf : Fin (m + 1) → ℝ := fun j ↦
    cdf (Q.map (Function.uncurry V)) (V (X_testC j ω).1 (X_testC j ω).2)
  let s_vec : Fin (m + 1) → ℝ := wcsThreshold q (wcsLOOCount q w V
    (fun i : Fin (n + 1) ↦ Z_cal i ω) (fun j ↦ (X_testC j ω).1) (fun j ↦ (X_testC j ω).2))
  have hp_det_bdd := bdd_abs_sub_Icc (fun j : ℕ ↦ weightedConformalPVal w V
      (fun i : Fin (n + 1) ↦ Z_cal i ω) (X_testC j ω).1 (X_testC j ω).2)
    (fun j : ℕ ↦ cdf (Q.map (Function.uncurry V)) (V (X_testC j ω).1 (X_testC j ω).2))
    (fun j ↦ (rwPVal_sand h.weight_nonneg V _ _ _ ⟨le_rfl, zero_le_one⟩).2.1)
    (fun _ ↦ ⟨cdf_nonneg _ _, cdf_le_one _ _⟩)
  have hp_rand_bdd := bdd_abs_sub_Icc (fun j : ℕ ↦ randWeightedConformalPVal w V
      (fun i : Fin (n + 1) ↦ Z_cal i ω) (X_testC j ω).1 (X_testC j ω).2 (U j ω))
    (fun j : ℕ ↦ cdf (Q.map (Function.uncurry V)) (V (X_testC j ω).1 (X_testC j ω).2))
    (fun j ↦ (rwPVal_sand h.weight_nonneg V _ _ _ (hUω j)).1)
    (fun _ ↦ ⟨cdf_nonneg _ _, cdf_le_one _ _⟩)
  have hs_bdd := bdd_abs_sub_Icc s_vec (fun _ ↦ t_star) (fun j ↦ by
    have hm_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hmul := mul_storeyBHThreshold_eq_mul_card_bhRejectionSet (Nat.succ_pos m) ⟨hq.1, hq.2.le⟩
      (auxWeightedPValVec w V (fun i : Fin (n + 1) ↦ Z_cal i ω) (fun j ↦ (X_testC j ω).1)
        (fun j ↦ (X_testC j ω).2) j)
    rw [← wcsCalibBHSet_def, ← wcsLOOCount_def] at hmul
    have hsj : s_vec j = storeyBHThreshold q (auxWeightedPValVec w V
        (fun i : Fin (n + 1) ↦ Z_cal i ω) (fun j ↦ (X_testC j ω).1)
        (fun j ↦ (X_testC j ω).2) j) := by
      dsimp only [s_vec]; rw [wcsThreshold_def, Fintype.card_fin]
      field_simp [hm_ne]; exact hmul.symm
    rw [hsj]; exact ⟨storeyBHThreshold_nonneg ⟨hq.1, hq.2.le⟩ _,
      storeyBHThreshold_le_one ⟨hq.1, hq.2.le⟩ _⟩) (fun _ ↦ ⟨ht0.le, ht1.le⟩)
  have hgc_bdd := bdd_abs_sub_Icc (fun t ↦ ((m + 1 : ℕ) : ℝ)⁻¹ * ∑ l : Fin (m + 1),
      if p_inf l ≤ t then (1 : ℝ) else 0) (asympNoTiePValCDF Q Q_XC V)
    (fun t ↦ ⟨mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num),
      (inv_mul_le_iff₀ hm_pos).mpr <| (Finset.sum_le_sum (g := fun _ ↦ (1 : ℝ)) fun _ _ ↦ by
        split_ifs <;> norm_num).trans (by simp)⟩)
    (fun t ↦ by rw [asympNoTiePValCDF_def]; exact ⟨measureReal_nonneg, measureReal_le_one⟩)
  have hks1 := (abs_lt.mp ((le_csSup hgc_bdd ⟨t_star + η, rfl⟩).trans_lt
    ((le_abs_self _).trans_lt hm))).2
  have hks2 := (abs_lt.mp ((le_csSup hgc_bdd ⟨t_star - 2 * η, rfl⟩).trans_lt
    ((le_abs_self _).trans_lt hm))).1
  rw [abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hm_pos.le)]
  exact symmDiff_div_m_lt t_star η ε
    (asympNoTiePValCDF Q Q_XC V (t_star + η)) (asympNoTiePValCDF Q Q_XC V (t_star - 2 * η))
    p_det p_rand s_vec (fun _ ↦ storeyBHThreshold q p_rand) p_inf hη_pos
    (fun j ↦ (le_csSup hp_det_bdd ⟨(j : ℕ), rfl⟩).trans ((le_abs_self _).trans hn1.le))
    (fun j ↦ (le_csSup hp_rand_bdd ⟨(j : ℕ), rfl⟩).trans ((le_abs_self _).trans hn2.le))
    (fun j ↦ (le_csSup hs_bdd ⟨j, rfl⟩).trans ((le_abs_self _).trans hmn2.le)) (fun _ ↦ hmn1.le)
    _ _ (fun j ↦ by rw [wcsAlgFirstStepSet_def, mem_wcsFirstStepSet_iff])
    (fun j ↦ by rw [bhRejectionSet_eq_filter_storeyBHThreshold ⟨hq.1, hq.2.le⟩ p_rand]; simp)
    (by linarith) (by linarith) hG_diff

/-- **Proposition 3.4(ii), asymptotic rejection proportions (`appendix.tex:1527-1553`)**:
`#ℛ^{(1)} / (m + 1) → G_∞(t^*)` and `#ℛ_BH / (m + 1) → G_∞(t^*)` a.s. along `atTop ×ˢ atTop`. -/
theorem tendsto_card_firstStep_and_bh_div_m_ae
    {μ : Measure Ω} [IsProbabilityMeasure μ] {P Q Q_XC : Measure (𝒳 × 𝒴)} {w : 𝒳 → ℝ}
    (h : IsCovariateShift P Q w) {M : ℝ} (hM : 0 < M) (hwM : ∀ x, w x ≤ M) {V : 𝒳 → 𝒴 → ℝ}
    (hV : Measurable (Function.uncurry V)) [NullSingletonClass (Q.map (Function.uncurry V))]
    {Z_cal : ℕ → Ω → 𝒳 × 𝒴} (hZ_cal : ∀ i, Measurable (Z_cal i)) (hZ_map : ∀ i, μ.map (Z_cal i) = P)
    (hZ_indep : Pairwise fun i j ↦ IndepFun (Z_cal i) (Z_cal j) μ) {X_testC : ℕ → Ω → 𝒳 × 𝒴}
    (hX_meas : ∀ l, Measurable (X_testC l)) (hX_map : ∀ l, μ.map (X_testC l) = Q_XC)
    (hX_indep : Pairwise fun l r ↦ IndepFun (X_testC l) (X_testC r) μ) {U : ℕ → Ω → ℝ}
    (hU : ∀ᵐ ω ∂μ, ∀ j : ℕ, U j ω ∈ Set.Icc (0 : ℝ) 1) {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1)
    (hex : ∃ t' ∈ Set.Ioc (0 : ℝ) 1, asympNoTieBHRatio Q Q_XC V t' < ENNReal.ofReal q)
    (hleft : ∀ ε > 0, ∃ t ∈ Set.Ioo (asympNoTieBHThreshold Q Q_XC V q - ε)
      (asympNoTieBHThreshold Q Q_XC V q), asympNoTieBHRatio Q Q_XC V t < ENNReal.ofReal q) :
    ∀ᵐ ω ∂μ,
      Tendsto (fun mn : ℕ × ℕ ↦ (#(wcsAlgFirstStepSet q w V (fun i : Fin (mn.2 + 1) ↦ Z_cal i ω)
          (fun j : Fin (mn.1 + 1) ↦ (X_testC j ω).1) (fun j ↦ (X_testC j ω).2)) : ℝ) /
        ((mn.1 + 1 : ℕ) : ℝ)) (atTop ×ˢ atTop)
        (𝓝 (asympNoTiePValCDF Q Q_XC V (asympNoTieBHThreshold Q Q_XC V q))) ∧
      Tendsto (fun mn : ℕ × ℕ ↦ (#(bhRejectionSet q fun j : Fin (mn.1 + 1) ↦
          randWeightedConformalPVal w V (fun i : Fin (mn.2 + 1) ↦ Z_cal i ω) (X_testC j ω).1
            (X_testC j ω).2 (U j ω)) : ℝ) / ((mn.1 + 1 : ℕ) : ℝ)) (atTop ×ˢ atTop)
        (𝓝 (asympNoTiePValCDF Q Q_XC V (asympNoTieBHThreshold Q Q_XC V q))) := by
  have : IsProbabilityMeasure Q_XC :=
    ⟨by rw [← hX_map 0, Measure.map_apply (hX_meas 0) MeasurableSet.univ]; simp⟩
  set t_star := asympNoTieBHThreshold Q Q_XC V q
  obtain ⟨_, hfp, _, _⟩ := asympNoTiePValLaw_singleton_threshold_eq_zero Q Q_XC hV hq hex hleft
  have hG_eq : asympNoTiePValCDF Q Q_XC V t_star = q⁻¹ * t_star := by
    field_simp [hq.1.ne']; linarith
  filter_upwards [tendsto_storeyBHThreshold_rand_ae h hM hwM hV hZ_cal hZ_map hZ_indep hX_meas
      hX_map hX_indep hU hq hex hleft,
    tendsto_card_symmDiff_firstStep_bh_div_m_ae h hM hwM hV hZ_cal hZ_map hZ_indep hX_meas hX_map
      hX_indep hU hq hex hleft] with ω htau hsymm
  have h_bh : Tendsto (fun mn : ℕ × ℕ ↦ (#(bhRejectionSet q fun j : Fin (mn.1 + 1) ↦
      randWeightedConformalPVal w V (fun i : Fin (mn.2 + 1) ↦ Z_cal i ω) (X_testC j ω).1
        (X_testC j ω).2 (U j ω)) : ℝ) / ((mn.1 + 1 : ℕ) : ℝ))
      (atTop ×ˢ atTop) (𝓝 (asympNoTiePValCDF Q Q_XC V t_star)) := by
    rw [hG_eq]; refine (htau.const_mul q⁻¹).congr fun mn ↦ ?_
    have hm_ne : ((mn.1 + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hmul := mul_storeyBHThreshold_eq_mul_card_bhRejectionSet (Nat.succ_pos mn.1)
      ⟨hq.1, hq.2.le⟩ fun j : Fin (mn.1 + 1) ↦ randWeightedConformalPVal w V
        (fun i : Fin (mn.2 + 1) ↦ Z_cal i ω) (X_testC j ω).1 (X_testC j ω).2 (U j ω)
    field_simp [hq.1.ne', hm_ne]; linarith
  exact ⟨tendsto_div_of_symmDiff_m (by simpa only [symmDiff_comm] using hsymm) h_bh, h_bh⟩

/-- **Proposition 3.4(ii), `|ℛ^{(1)} ∆ ℛ_BH| / |ℛ^{(1)}| → 0` and
`|ℛ^{(1)} ∆ ℛ_BH| / |ℛ_BH| → 0` a.s.** (`sec3_method.tex:248-249`, `appendix.tex:1554-1558`). -/
theorem tendsto_card_symmDiff_firstStep_bh_div_ae
    {μ : Measure Ω} [IsProbabilityMeasure μ] {P Q Q_XC : Measure (𝒳 × 𝒴)} {w : 𝒳 → ℝ}
    (h : IsCovariateShift P Q w) {M : ℝ} (hM : 0 < M) (hwM : ∀ x, w x ≤ M) {V : 𝒳 → 𝒴 → ℝ}
    (hV : Measurable (Function.uncurry V)) [NullSingletonClass (Q.map (Function.uncurry V))]
    {Z_cal : ℕ → Ω → 𝒳 × 𝒴} (hZ_cal : ∀ i, Measurable (Z_cal i)) (hZ_map : ∀ i, μ.map (Z_cal i) = P)
    (hZ_indep : Pairwise fun i j ↦ IndepFun (Z_cal i) (Z_cal j) μ) {X_testC : ℕ → Ω → 𝒳 × 𝒴}
    (hX_meas : ∀ l, Measurable (X_testC l)) (hX_map : ∀ l, μ.map (X_testC l) = Q_XC)
    (hX_indep : Pairwise fun l r ↦ IndepFun (X_testC l) (X_testC r) μ) {U : ℕ → Ω → ℝ}
    (hU : ∀ᵐ ω ∂μ, ∀ j : ℕ, U j ω ∈ Set.Icc (0 : ℝ) 1) {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1)
    (hex : ∃ t' ∈ Set.Ioc (0 : ℝ) 1, asympNoTieBHRatio Q Q_XC V t' < ENNReal.ofReal q)
    (hleft : ∀ ε > 0, ∃ t ∈ Set.Ioo (asympNoTieBHThreshold Q Q_XC V q - ε)
      (asympNoTieBHThreshold Q Q_XC V q), asympNoTieBHRatio Q Q_XC V t < ENNReal.ofReal q) :
    ∀ᵐ ω ∂μ,
      Tendsto (fun mn : ℕ × ℕ ↦
        let R1 := wcsAlgFirstStepSet q w V (fun i : Fin (mn.2 + 1) ↦ Z_cal i ω)
          (fun j : Fin (mn.1 + 1) ↦ (X_testC j ω).1) (fun j ↦ (X_testC j ω).2)
        let R_BH := bhRejectionSet q fun j : Fin (mn.1 + 1) ↦ randWeightedConformalPVal w V
          (fun i : Fin (mn.2 + 1) ↦ Z_cal i ω) (X_testC j ω).1 (X_testC j ω).2 (U j ω)
        (#(symmDiff R1 R_BH) : ℝ) / (#R1 : ℝ)) (atTop ×ˢ atTop) (𝓝 0) ∧
      Tendsto (fun mn : ℕ × ℕ ↦
        let R1 := wcsAlgFirstStepSet q w V (fun i : Fin (mn.2 + 1) ↦ Z_cal i ω)
          (fun j : Fin (mn.1 + 1) ↦ (X_testC j ω).1) (fun j ↦ (X_testC j ω).2)
        let R_BH := bhRejectionSet q fun j : Fin (mn.1 + 1) ↦ randWeightedConformalPVal w V
          (fun i : Fin (mn.2 + 1) ↦ Z_cal i ω) (X_testC j ω).1 (X_testC j ω).2 (U j ω)
        (#(symmDiff R1 R_BH) : ℝ) / (#R_BH : ℝ)) (atTop ×ˢ atTop) (𝓝 0) := by
  have : IsProbabilityMeasure Q_XC :=
    ⟨by rw [← hX_map 0, Measure.map_apply (hX_meas 0) MeasurableSet.univ]; simp⟩
  obtain ⟨_, hfp, ht_pos, _⟩ :=
    asympNoTiePValLaw_singleton_threshold_eq_zero Q Q_XC hV hq hex hleft
  have hG_pos : 0 < asympNoTiePValCDF Q Q_XC V (asympNoTieBHThreshold Q Q_XC V q) :=
    pos_of_mul_pos_right (by linarith) hq.1.le
  filter_upwards [tendsto_card_symmDiff_firstStep_bh_div_m_ae h hM hwM hV hZ_cal hZ_map hZ_indep
      hX_meas hX_map hX_indep hU hq hex hleft,
    tendsto_card_firstStep_and_bh_div_m_ae h hM hwM hV hZ_cal hZ_map hZ_indep hX_meas hX_map
      hX_indep hU hq hex hleft] with ω hsymm ⟨hR1, hBH⟩
  exact tendsto_symmDiff_div_both hG_pos hsymm hR1 hBH

/-- **Proposition 3.4(ii), `|ℛ^{(1)} ∆ ℛ_homo| / |ℛ^{(1)}| → 0` and
`|ℛ_BH ∆ ℛ_homo| / |ℛ_BH| → 0` in probability** (`sec3_method.tex:250-251`,
`appendix.tex:1560-1625`), with independent `ξ₀ ~ unitIntervalMeasure`. -/
theorem tendstoInMeasure_card_symmDiff_homo
    {μ : Measure Ω} [IsProbabilityMeasure μ] {P Q Q_XC : Measure (𝒳 × 𝒴)} {w : 𝒳 → ℝ}
    (h : IsCovariateShift P Q w) {M : ℝ} (hM : 0 < M) (hwM : ∀ x, w x ≤ M) {V : 𝒳 → 𝒴 → ℝ}
    (hV : Measurable (Function.uncurry V)) [NullSingletonClass (Q.map (Function.uncurry V))]
    {Z_cal : ℕ → Ω → 𝒳 × 𝒴} (hZ_cal : ∀ i, Measurable (Z_cal i)) (hZ_map : ∀ i, μ.map (Z_cal i) = P)
    (hZ_indep : Pairwise fun i j ↦ IndepFun (Z_cal i) (Z_cal j) μ) {X_testC : ℕ → Ω → 𝒳 × 𝒴}
    (hX_meas : ∀ l, Measurable (X_testC l)) (hX_map : ∀ l, μ.map (X_testC l) = Q_XC)
    (hX_indep : Pairwise fun l r ↦ IndepFun (X_testC l) (X_testC r) μ) {U : ℕ → Ω → ℝ}
    (hU : ∀ᵐ ω ∂μ, ∀ j : ℕ, U j ω ∈ Set.Icc (0 : ℝ) 1) {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1)
    (hex : ∃ t' ∈ Set.Ioc (0 : ℝ) 1, asympNoTieBHRatio Q Q_XC V t' < ENNReal.ofReal q)
    (hleft : ∀ ε > 0, ∃ t ∈ Set.Ioo (asympNoTieBHThreshold Q Q_XC V q - ε)
      (asympNoTieBHThreshold Q Q_XC V q), asympNoTieBHRatio Q Q_XC V t < ENNReal.ofReal q) :
    let μ' : Measure (Ω × ℝ) := μ.prod unitIntervalMeasure
    TendstoInMeasure μ' (fun mn (p : Ω × ℝ) ↦
        let R1 := wcsAlgFirstStepSet q w V (fun i : Fin (mn.2 + 1) ↦ Z_cal i p.1)
          (fun j : Fin (mn.1 + 1) ↦ (X_testC j p.1).1) (fun j ↦ (X_testC j p.1).2)
        let Rh := wcsAlgHomoSet q w V (fun i : Fin (mn.2 + 1) ↦ Z_cal i p.1)
          (fun j : Fin (mn.1 + 1) ↦ (X_testC j p.1).1) (fun j ↦ (X_testC j p.1).2) p.2
        (#(symmDiff R1 Rh) : ℝ) / (#R1 : ℝ)) (atTop ×ˢ atTop) 0 ∧
    TendstoInMeasure μ' (fun mn (p : Ω × ℝ) ↦
        let R_BH := bhRejectionSet q fun j : Fin (mn.1 + 1) ↦ randWeightedConformalPVal w V
          (fun i : Fin (mn.2 + 1) ↦ Z_cal i p.1) (X_testC j p.1).1 (X_testC j p.1).2 (U j p.1)
        let Rh := wcsAlgHomoSet q w V (fun i : Fin (mn.2 + 1) ↦ Z_cal i p.1)
          (fun j : Fin (mn.1 + 1) ↦ (X_testC j p.1).1) (fun j ↦ (X_testC j p.1).2) p.2
        (#(symmDiff R_BH Rh) : ℝ) / (#R_BH : ℝ)) (atTop ×ˢ atTop) 0 := by
  intro μ'
  have : IsProbabilityMeasure Q_XC :=
    ⟨by rw [← hX_map 0, Measure.map_apply (hX_meas 0) MeasurableSet.univ]; simp⟩
  have : IsProbabilityMeasure unitIntervalMeasure := isProbabilityMeasure_unitIntervalMeasure
  have : IsProbabilityMeasure μ' := inferInstance
  set G_star := asympNoTiePValCDF Q Q_XC V (asympNoTieBHThreshold Q Q_XC V q)
  obtain ⟨_, hfp, ht_pos, _⟩ :=
    asympNoTiePValLaw_singleton_threshold_eq_zero Q Q_XC hV hq hex hleft
  have hG_pos : 0 < G_star := pos_of_mul_pos_right (by linarith) hq.1.le
  have hG_nn : 0 ≤ G_star := by dsimp [G_star]; rw [asympNoTiePValCDF_def]; exact measureReal_nonneg
  have hG_le1 : G_star ≤ 1 := by
    dsimp [G_star]; rw [asympNoTiePValCDF_def]; exact measureReal_le_one
  let R1Fn (mn : ℕ × ℕ) (ω : Ω) := wcsAlgFirstStepSet q w V (fun i : Fin (mn.2 + 1) ↦ Z_cal i ω)
    (fun j : Fin (mn.1 + 1) ↦ (X_testC j ω).1) (fun j ↦ (X_testC j ω).2)
  let RhFn (mn : ℕ × ℕ) (p : Ω × ℝ) := wcsAlgHomoSet q w V (fun i : Fin (mn.2 + 1) ↦ Z_cal i p.1)
    (fun j : Fin (mn.1 + 1) ↦ (X_testC j p.1).1) (fun j ↦ (X_testC j p.1).2) p.2
  have hR1_m (mn : ℕ × ℕ) : Measurable (R1Fn mn) := measurable_wcsAlgFirstStepSet q
    h.measurable_weight hV (measurable_pi_iff.mpr fun i ↦ hZ_cal i)
    (measurable_pi_iff.mpr fun j ↦ measurable_fst.comp (hX_meas j))
    (measurable_pi_iff.mpr fun j ↦ measurable_snd.comp (hX_meas j))
  let Good (δ : ℝ) (mn : ℕ × ℕ) : Set Ω := (⋂ j : Fin (mn.1 + 1), {ω |
      |((mn.1 + 1 : ℕ) : ℝ)⁻¹ * (wcsLOOCount q w V (fun i : Fin (mn.2 + 1) ↦ Z_cal i ω)
        (fun r ↦ (X_testC r ω).1) (fun r ↦ (X_testC r ω).2) j : ℝ) - G_star| ≤
        δ / 2 * G_star}) ∩
    ({ω | (1 - δ / 2) * G_star ≤ (#(R1Fn mn ω) : ℝ) / ((mn.1 + 1 : ℕ) : ℝ)} ∩
     {ω | (#(R1Fn mn ω) : ℝ) / ((mn.1 + 1 : ℕ) : ℝ) ≤ (1 + δ / 2) * G_star})
  have hGood_meas (δ : ℝ) (mn : ℕ × ℕ) : MeasurableSet (Good δ mn) := by
    have hm_card : Measurable fun ω ↦ (#(R1Fn mn ω) : ℝ) / ((mn.1 + 1 : ℕ) : ℝ) :=
      ((Measurable.of_discrete (f := fun S : Finset (Fin (mn.1 + 1)) ↦ (#S : ℝ))).comp
        (hR1_m mn)).div_const _
    exact (MeasurableSet.iInter fun j ↦ measurableSet_le (continuous_abs.measurable.comp
      ((measurable_const.mul ((Measurable.of_discrete (f := fun k : ℕ ↦ (k : ℝ))).comp
        (measurable_wcsLOOCount q h.measurable_weight hV (measurable_pi_iff.mpr fun i ↦ hZ_cal i)
          (measurable_pi_iff.mpr fun j ↦ measurable_fst.comp (hX_meas j))
          (measurable_pi_iff.mpr fun j ↦ measurable_snd.comp (hX_meas j)) j))).sub_const _))
      measurable_const).inter ((measurableSet_le measurable_const hm_card).inter
      (measurableSet_le hm_card measurable_const))
  have hU0 : ∀ᵐ ω ∂μ, ∀ j : ℕ, (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
    ae_of_all _ fun _ _ ↦ ⟨le_rfl, zero_le_one⟩
  have hU1 : ∀ᵐ ω ∂μ, ∀ j : ℕ, (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
    ae_of_all _ fun _ _ ↦ ⟨zero_le_one, le_rfl⟩
  have h_r1_div := tendsto_card_firstStep_and_bh_div_m_ae h hM hwM hV hZ_cal hZ_map hZ_indep
    hX_meas hX_map hX_indep hU1 hq hex hleft
  have hGood_ev {δ : ℝ} (hδ_pos : 0 < δ) :
      ∀ᵐ ω ∂μ, ∀ᶠ mn : ℕ × ℕ in atTop ×ˢ atTop, ω ∈ Good δ mn := by
    filter_upwards [tendsto_sSup_wcsLOOCount_div_ae h hM hwM hV hZ_cal hZ_map hZ_indep
        hX_meas hX_map hX_indep hq hex hleft, h_r1_div] with ω ⟨hloo, _⟩ ⟨hR1, _⟩
    refine ((hloo.eventually (Metric.ball_mem_nhds 0 (by positivity : 0 < δ / 2 * G_star))).and
      (hR1.eventually (Metric.ball_mem_nhds G_star (by positivity : 0 < δ / 2 * G_star)))).mono
      fun mn ⟨hm1, hm2⟩ ↦ ?_
    rw [Real.dist_eq, sub_zero] at hm1; rw [Real.dist_eq] at hm2
    have hbdd_l := bdd_abs_sub_Icc (fun j : Fin (mn.1 + 1) ↦ ((mn.1 + 1 : ℕ) : ℝ)⁻¹ *
      (wcsLOOCount q w V (fun i : Fin (mn.2 + 1) ↦ Z_cal i ω) (fun r ↦ (X_testC r ω).1)
        (fun r ↦ (X_testC r ω).2) j : ℝ)) (fun _ ↦ G_star) (fun j ↦ ⟨by positivity,
      (inv_mul_le_iff₀ (by positivity)).mpr <| by
        have hk1 : (wcsLOOCount q w V (fun i : Fin (mn.2 + 1) ↦ Z_cal i ω)
            (fun r ↦ (X_testC r ω).1) (fun r ↦ (X_testC r ω).2) j : ℝ) ≤
            ((mn.1 + 1 : ℕ) : ℝ) := by exact_mod_cast wcsLOOCount_le_card q w V _ _ _ j
        linarith⟩) (fun _ ↦ ⟨hG_nn, hG_le1⟩)
    exact ⟨mem_iInter.mpr fun j ↦ (le_csSup hbdd_l ⟨j, rfl⟩).trans
        ((le_abs_self _).trans_lt hm1).le,
      show (1 - δ / 2) * G_star ≤ (#(R1Fn mn ω) : ℝ) / ((mn.1 + 1 : ℕ) : ℝ) by
        dsimp only [R1Fn]; rw [sub_mul, one_mul]; linarith [(abs_lt.mp hm2).1],
      show (#(R1Fn mn ω) : ℝ) / ((mn.1 + 1 : ℕ) : ℝ) ≤ (1 + δ / 2) * G_star by
        dsimp only [R1Fn]; rw [add_mul, one_mul]; linarith [(abs_lt.mp hm2).2]⟩
  have him_r1 : TendstoInMeasure μ' (fun mn (p : Ω × ℝ) ↦
      (#(symmDiff (R1Fn mn p.1) (RhFn mn p)) : ℝ) / (#(R1Fn mn p.1) : ℝ)) (atTop ×ˢ atTop) 0 := by
    rw [tendstoInMeasure_iff_measureReal_dist]; intro ε hε; rw [Metric.tendsto_nhds]; intro η hη
    set δ := min (1 / 4 : ℝ) (min (ε / 10) (η / 8)); have hδ_pos : 0 < δ := by positivity
    have hδ_lt : δ ≤ 1 / 4 := min_le_left _ _
    have hδ_eps : δ ≤ ε / 10 := (min_le_right _ _).trans (min_le_left _ _)
    have hδ_eta : δ ≤ η / 8 := (min_le_right _ _).trans (min_le_right _ _)
    have hm_large : ∀ᶠ m : ℕ in atTop, 2 ≤ (δ / 2 : ℝ) * ((m + 1 : ℕ) : ℝ) * G_star :=
      (((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)).const_mul_atTop
        (by positivity : 0 < δ / 2) |>.atTop_mul_const hG_pos).eventually
        (Filter.eventually_ge_atTop 2)
    refine ((tendsto_fst.eventually hm_large).and ((tendsto_prob_ae_prod_one (hGood_meas δ)
      (hGood_ev hδ_pos)).eventually (Metric.ball_mem_nhds 1 (by positivity : 0 < η / 4)))).mono
      fun mn ⟨hm_ge, hGprob⟩ ↦ ?_
    rw [Real.dist_eq] at hGprob; set c : ℝ := (1 - 2 * δ) / (1 + δ / 2)
    have hc_01 : c ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).mpr (by linarith)⟩
    let E_good : Set (Ω × ℝ) := (Good δ mn) ×ˢ Set.Icc 0 c
    have hE_meas : MeasurableSet E_good := (hGood_meas δ mn).prod measurableSet_Icc
    have hSub1 : {p : Ω × ℝ | ε ≤ dist ((#(symmDiff (R1Fn mn p.1) (RhFn mn p)) : ℝ) /
        (#(R1Fn mn p.1) : ℝ)) 0} ⊆ E_goodᶜ := fun ⟨ω, ξ₀⟩ hp ⟨hω, hξ₀⟩ ↦ by
      let r : ℕ := Nat.floor ((1 - δ) * ((mn.1 + 1 : ℕ) : ℝ) * G_star)
      have hm_pos : (0 : ℝ) < ((mn.1 + 1 : ℕ) : ℝ) := by positivity
      have hr_lb : (1 - 3 * δ / 2) * ((mn.1 + 1 : ℕ) : ℝ) * G_star ≤ (r : ℝ) := by
        linarith [Nat.sub_one_lt_floor ((1 - δ) * ((mn.1 + 1 : ℕ) : ℝ) * G_star)]
      have hr_pos : 1 ≤ r := by exact_mod_cast (by nlinarith : (1 : ℝ) ≤ (r : ℝ))
      have hR1_lb : (1 - δ / 2) * ((mn.1 + 1 : ℕ) : ℝ) * G_star ≤ (#(R1Fn mn ω) : ℝ) := by
        have h' : (1 - δ / 2) * G_star ≤ (#(R1Fn mn ω) : ℝ) / ((mn.1 + 1 : ℕ) : ℝ) := hω.2.1
        rw [le_div_iff₀ hm_pos] at h'; linarith
      have hR1_ub : (#(R1Fn mn ω) : ℝ) ≤ (1 + δ / 2) * ((mn.1 + 1 : ℕ) : ℝ) * G_star := by
        have h' : (#(R1Fn mn ω) : ℝ) / ((mn.1 + 1 : ℕ) : ℝ) ≤ (1 + δ / 2) * G_star := hω.2.2
        rw [div_le_iff₀ hm_pos] at h'; linarith
      have hr_le_R1 : r ≤ #(R1Fn mn ω) := by exact_mod_cast (by nlinarith [Nat.floor_le (by
        have : 0 ≤ 1 - δ := by linarith [hδ_lt]
        positivity : 0 ≤ (1 - δ) * ((mn.1 + 1 : ℕ) : ℝ) * G_star)] :
        (r : ℝ) ≤ (#(R1Fn mn ω) : ℝ))
      have h_cond (j : Fin (mn.1 + 1)) (hj : j ∈ R1Fn mn ω) :
          ξ₀ * (wcsLOOCount q w V (fun i : Fin (mn.2 + 1) ↦ Z_cal i ω) (fun r ↦ (X_testC r ω).1)
            (fun r ↦ (X_testC r ω).2) j : ℝ) ≤ (r : ℝ) := by
        have hloo_ub : (wcsLOOCount q w V (fun i : Fin (mn.2 + 1) ↦ Z_cal i ω)
            (fun r ↦ (X_testC r ω).1) (fun r ↦ (X_testC r ω).2) j : ℝ) ≤
            (1 + δ / 2) * ((mn.1 + 1 : ℕ) : ℝ) * G_star := by
          have := mul_le_mul_of_nonneg_left (abs_le.mp (mem_iInter.mp hω.1 j)).2 hm_pos.le
          rw [mul_sub, ← mul_assoc, mul_inv_cancel₀ hm_pos.ne', one_mul] at this; linarith
        have hξ_le : ξ₀ * (1 + δ / 2) ≤ 1 - 2 * δ := by
          have := hξ₀.2; dsimp [c] at this; rwa [le_div_iff₀ (by linarith)] at this
        have h_num : ξ₀ * ((1 + δ / 2) * ((mn.1 + 1 : ℕ) : ℝ) * G_star) ≤
            (1 - 2 * δ) * ((mn.1 + 1 : ℕ) : ℝ) * G_star := by nlinarith [hm_pos, hG_pos]
        exact (mul_le_mul_of_nonneg_left hloo_ub hξ₀.1).trans (h_num.trans ((by nlinarith :
          (1 - 2 * δ) * ((mn.1 + 1 : ℕ) : ℝ) * G_star ≤
            (1 - 3 * δ / 2) * ((mn.1 + 1 : ℕ) : ℝ) * G_star).trans hr_lb))
      have hr_le_homo : r ≤ wcsHomoCount q (fun j : Fin (mn.1 + 1) ↦ weightedConformalPVal w V
          (fun i : Fin (mn.2 + 1) ↦ Z_cal i ω) (X_testC j ω).1 (X_testC j ω).2) (wcsLOOCount q w V
            (fun i : Fin (mn.2 + 1) ↦ Z_cal i ω) (fun r ↦ (X_testC r ω).1)
            (fun r ↦ (X_testC r ω).2)) ξ₀ := by
        rw [wcsHomoCount_def, wcsHeteCount_def]
        refine le_stepUpCount_of_le_card_filter idThreshold _ hr_pos
          (hr_le_R1.trans (Finset.card_le_univ _ |>.trans (by simp)))
          (hr_le_R1.trans (Finset.card_le_card fun j hj ↦ Finset.mem_filter.mpr
            ⟨Finset.mem_univ j, by
              rw [idThreshold_def, wcsEffectiveScore_le_natCast_iff _ _ _ _ _
                (by simpa using hr_le_R1.trans (Finset.card_le_univ _))]
              exact ⟨by
                dsimp only [R1Fn] at hj; rwa [wcsAlgFirstStepSet_def, mem_wcsFirstStepSet_iff]
                  at hj, h_cond j hj⟩⟩))
      have hsub_h : RhFn mn (ω, ξ₀) ⊆ R1Fn mn ω := by
        dsimp only [RhFn, R1Fn]; rw [wcsAlgHomoSet_def, wcsAlgFirstStepSet_def]
        exact wcsHomoSet_subset_wcsFirstStepSet _ _ _ _
      have hcard_diff : (#(symmDiff (R1Fn mn ω) (RhFn mn (ω, ξ₀))) : ℝ) =
          (#(R1Fn mn ω) : ℝ) - (#(RhFn mn (ω, ξ₀)) : ℝ) := by
        rw [symmDiff_def, Finset.sdiff_eq_empty_iff_subset.mpr hsub_h, Finset.union_empty]
        have h1 : (#(R1Fn mn ω \ RhFn mn (ω, ξ₀)) : ℝ) + (#(RhFn mn (ω, ξ₀)) : ℝ) =
            (#(R1Fn mn ω) : ℝ) := by exact_mod_cast Finset.card_sdiff_add_card_eq_card hsub_h
        linarith
      have hr_ge : (r : ℝ) ≤ (#(RhFn mn (ω, ξ₀)) : ℝ) := by
        rw [show #(RhFn mn (ω, ξ₀)) = wcsHomoCount q _ _ ξ₀ from by
          dsimp only [RhFn]; rw [wcsAlgHomoSet_def, card_wcsHomoSet]]
        exact_mod_cast hr_le_homo
      have hden_pos : 0 < (#(R1Fn mn ω) : ℝ) := by nlinarith
      have h_goal : ε ≤ (#(symmDiff (R1Fn mn ω) (RhFn mn (ω, ξ₀))) : ℝ) /
          (#(R1Fn mn ω) : ℝ) := by
        have h0 : ε ≤ dist ((#(symmDiff (R1Fn mn ω) (RhFn mn (ω, ξ₀))) : ℝ) /
            (#(R1Fn mn ω) : ℝ)) 0 := hp
        rwa [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _)
          (Nat.cast_nonneg _))] at h0
      rw [le_div_iff₀ hden_pos] at h_goal
      have hratio : 2 * δ < ε * (1 - δ / 2) := by nlinarith
      nlinarith
    have hE_real : 1 - η < μ'.real E_good := by
      have hunit_c : unitIntervalMeasure.real (Set.Icc 0 c) = c := by
        have hinter : Set.Icc (0 : ℝ) c ∩ Set.Icc 0 1 = Set.Icc 0 c :=
          Set.inter_eq_left.mpr (Set.Icc_subset_Icc_right hc_01.2)
        rw [unitIntervalMeasure_def, Measure.real, Measure.restrict_apply measurableSet_Icc,
          hinter, Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal hc_01.1]
      have hprod_eq : μ'.real E_good = μ.real (Good δ mn) * c := by
        simp only [E_good, μ', Measure.real, Measure.prod_prod, ENNReal.toReal_mul]
        rw [← Measure.real, ← Measure.real, hunit_c]
      have hc_lb : 1 - 3 * δ ≤ c := by
        dsimp [c]; rw [le_div_iff₀ (by linarith)]; nlinarith [hδ_pos]
      rw [hprod_eq]
      nlinarith [hc_01.1, measureReal_nonneg (μ := μ) (s := Good δ mn), (abs_lt.mp hGprob).1]
    have h_compl : μ'.real E_goodᶜ = 1 - μ'.real E_good := by
      rw [measureReal_compl hE_meas, probReal_univ]
    have hlt := (measureReal_mono hSub1).trans_lt (by linarith : μ'.real E_goodᶜ < η)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]; exact hlt
  refine ⟨him_r1, ?_⟩
  let RBH (u : ℝ) (mn : ℕ × ℕ) (ω : Ω) := bhRejectionSet q fun j : Fin (mn.1 + 1) ↦
    randWeightedConformalPVal w V (fun i : Fin (mn.2 + 1) ↦ Z_cal i ω)
      (X_testC j ω).1 (X_testC j ω).2 u
  let RBHFn (mn : ℕ × ℕ) (ω : Ω) := bhRejectionSet q fun j : Fin (mn.1 + 1) ↦
    randWeightedConformalPVal w V (fun i : Fin (mn.2 + 1) ↦ Z_cal i ω)
      (X_testC j ω).1 (X_testC j ω).2 (U j ω)
  have hm_rbh (u : ℝ) (mn : ℕ × ℕ) : Measurable (RBH u mn) := measurable_bhRejectionSet q fun j ↦
    measurable_rwPVal_const h.measurable_weight hV hZ_cal hX_meas j u
  exact tendstoInMeasure_div_sandwich R1Fn (RBH 1) (RBH 0) RBHFn RhFn hG_pos hR1_m (hm_rbh 1)
    (hm_rbh 0) (hU.mono fun ω hUω mn ↦
      ⟨bhRejectionSet_anti_pvalues hq.1.le fun j ↦
        (rwPVal_sand h.weight_nonneg V _ _ _ (hUω j)).2.2.2.1,
       bhRejectionSet_anti_pvalues hq.1.le fun j ↦
        (rwPVal_sand h.weight_nonneg V _ _ _ (hUω j)).2.2.1⟩)
    him_r1 (h_r1_div.mono fun _ hω ↦ hω.1) (h_r1_div.mono fun _ hω ↦ hω.2)
    (tendsto_card_symmDiff_firstStep_bh_div_m_ae h hM hwM hV hZ_cal hZ_map hZ_indep
      hX_meas hX_map hX_indep hU1 hq hex hleft)
    (tendsto_card_symmDiff_firstStep_bh_div_m_ae h hM hwM hV hZ_cal hZ_map hZ_indep
      hX_meas hX_map hX_indep hU0 hq hex hleft)

end JointProposition34

/-! ### Section 3: Deterministic `weightedConformalPVal` and tie-inclusive BH/WCS equivalences -/

section DeterministicEquiv

variable {𝒳 𝒴 Ω : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [MeasurableSpace Ω]

/-- Deterministic `weightedConformalPVal` and `tieInclusiveConformalPVal` Storey BH thresholds
converge almost surely to `t^* = asympNoTieBHThreshold Q Q_XC V q` (`sec3_method.tex:70-101`). -/
theorem tendsto_storeyBHThreshold_det_tie_ae
    {μ : Measure Ω} [IsProbabilityMeasure μ] {P Q Q_XC : Measure (𝒳 × 𝒴)} {w : 𝒳 → ℝ}
    (h : IsCovariateShift P Q w) {M : ℝ} (hM : 0 < M) (hwM : ∀ x, w x ≤ M) {V : 𝒳 → 𝒴 → ℝ}
    (hV : Measurable (Function.uncurry V)) [NullSingletonClass (Q.map (Function.uncurry V))]
    {Z_cal : ℕ → Ω → 𝒳 × 𝒴} (hZ_cal : ∀ i, Measurable (Z_cal i)) (hZ_map : ∀ i, μ.map (Z_cal i) = P)
    (hZ_indep : Pairwise fun i j ↦ IndepFun (Z_cal i) (Z_cal j) μ) {X_testC : ℕ → Ω → 𝒳 × 𝒴}
    (hX_meas : ∀ l, Measurable (X_testC l)) (hX_map : ∀ l, μ.map (X_testC l) = Q_XC)
    (hX_indep : Pairwise fun l r ↦ IndepFun (X_testC l) (X_testC r) μ) {q : ℝ}
    (hq : q ∈ Set.Ioo (0 : ℝ) 1)
    (hex : ∃ t' ∈ Set.Ioc (0 : ℝ) 1, asympNoTieBHRatio Q Q_XC V t' < ENNReal.ofReal q)
    (hleft : ∀ ε > 0, ∃ t ∈ Set.Ioo (asympNoTieBHThreshold Q Q_XC V q - ε)
      (asympNoTieBHThreshold Q Q_XC V q), asympNoTieBHRatio Q Q_XC V t < ENNReal.ofReal q) :
    ∀ᵐ ω ∂μ,
      Tendsto (fun mn : ℕ × ℕ ↦ storeyBHThreshold q fun j : Fin (mn.1 + 1) ↦
        weightedConformalPVal w V (fun i : Fin (mn.2 + 1) ↦ Z_cal i ω) (X_testC j ω).1
          (X_testC j ω).2) (atTop ×ˢ atTop) (𝓝 (asympNoTieBHThreshold Q Q_XC V q)) ∧
      Tendsto (fun mn : ℕ × ℕ ↦ storeyBHThreshold q fun j : Fin (mn.1 + 1) ↦
        tieInclusiveConformalPVal w V (fun i : Fin (mn.2 + 1) ↦ Z_cal i ω) (X_testC j ω).1
          (X_testC j ω).2) (atTop ×ˢ atTop) (𝓝 (asympNoTieBHThreshold Q Q_XC V q)) := by
  have hU0 : ∀ᵐ ω ∂μ, ∀ j : ℕ, (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
    ae_of_all _ fun _ _ ↦ ⟨le_rfl, zero_le_one⟩
  have hU1 : ∀ᵐ ω ∂μ, ∀ j : ℕ, (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
    ae_of_all _ fun _ _ ↦ ⟨zero_le_one, le_rfl⟩
  filter_upwards [tendsto_storeyBHThreshold_rand_ae h hM hwM hV hZ_cal hZ_map hZ_indep hX_meas
      hX_map hX_indep hU0 hq hex hleft,
    tendsto_storeyBHThreshold_rand_ae h hM hwM hV hZ_cal hZ_map hZ_indep hX_meas hX_map hX_indep
      hU1 hq hex hleft] with ω h0 h1
  have h_tie : Tendsto (fun mn : ℕ × ℕ ↦ storeyBHThreshold q fun j : Fin (mn.1 + 1) ↦
      tieInclusiveConformalPVal w V (fun i : Fin (mn.2 + 1) ↦ Z_cal i ω) (X_testC j ω).1
        (X_testC j ω).2) (atTop ×ˢ atTop) (𝓝 (asympNoTieBHThreshold Q Q_XC V q)) :=
    h1.congr fun mn ↦ congrArg _ <| funext fun j ↦ by
      rw [tieInclusiveConformalPVal_def, randWeightedConformalPVal_def,
        randWeightedPValFromScores_one_eq_tieInclusivePValFromScores]
  refine ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le h_tie h0 (fun mn ↦ ?_) (fun mn ↦ ?_), h_tie⟩
  · exact storeyBHThreshold_anti ⟨hq.1, hq.2.le⟩ fun j ↦ by
      rw [weightedConformalPVal_def, tieInclusiveConformalPVal_def]
      exact weightedPValFromScores_le_tieInclusivePValFromScores
        (fun i ↦ h.weight_nonneg (Z_cal i ω).1) _ (h.weight_nonneg (X_testC j ω).1) _
  · exact storeyBHThreshold_anti ⟨hq.1, hq.2.le⟩ fun j ↦
      (rwPVal_sand h.weight_nonneg V _ _ _ ⟨le_rfl, zero_le_one⟩).2.2.2.2.1

/-- Deterministic `weightedConformalPVal` BH and `tieInclusiveConformalPVal` BH asymptotic
equivalences matching Algorithm 1 (`sec3_method.tex:70-101`): almost-sure vanishing of
`|ℛ^{(1)} ∆ ℛ_BH,det| / |ℛ^{(1)}|`, `|ℛ^{(1)} ∆ ℛ_BH,det| / |ℛ_BH,det|`, convergence in
probability of `|ℛ_BH,det ∆ ℛ_homo| / |ℛ_BH,det|`, and a.s. vanishing of
`|ℛ^{(1)} ∆ ℛ_tie| / |ℛ^{(1)}|`. -/
theorem tendsto_bhDet_and_tieInclusive_equiv
    {μ : Measure Ω} [IsProbabilityMeasure μ] {P Q Q_XC : Measure (𝒳 × 𝒴)} {w : 𝒳 → ℝ}
    (h : IsCovariateShift P Q w) {M : ℝ} (hM : 0 < M) (hwM : ∀ x, w x ≤ M) {V : 𝒳 → 𝒴 → ℝ}
    (hV : Measurable (Function.uncurry V)) [NullSingletonClass (Q.map (Function.uncurry V))]
    {Z_cal : ℕ → Ω → 𝒳 × 𝒴} (hZ_cal : ∀ i, Measurable (Z_cal i)) (hZ_map : ∀ i, μ.map (Z_cal i) = P)
    (hZ_indep : Pairwise fun i j ↦ IndepFun (Z_cal i) (Z_cal j) μ) {X_testC : ℕ → Ω → 𝒳 × 𝒴}
    (hX_meas : ∀ l, Measurable (X_testC l)) (hX_map : ∀ l, μ.map (X_testC l) = Q_XC)
    (hX_indep : Pairwise fun l r ↦ IndepFun (X_testC l) (X_testC r) μ) {q : ℝ}
    (hq : q ∈ Set.Ioo (0 : ℝ) 1)
    (hex : ∃ t' ∈ Set.Ioc (0 : ℝ) 1, asympNoTieBHRatio Q Q_XC V t' < ENNReal.ofReal q)
    (hleft : ∀ ε > 0, ∃ t ∈ Set.Ioo (asympNoTieBHThreshold Q Q_XC V q - ε)
      (asympNoTieBHThreshold Q Q_XC V q), asympNoTieBHRatio Q Q_XC V t < ENNReal.ofReal q) :
    (∀ᵐ ω ∂μ,
      Tendsto (fun mn : ℕ × ℕ ↦
        let R1 := wcsAlgFirstStepSet q w V (fun i : Fin (mn.2 + 1) ↦ Z_cal i ω)
          (fun j : Fin (mn.1 + 1) ↦ (X_testC j ω).1) (fun j ↦ (X_testC j ω).2)
        let R_det := bhRejectionSet q fun j : Fin (mn.1 + 1) ↦ weightedConformalPVal w V
          (fun i : Fin (mn.2 + 1) ↦ Z_cal i ω) (X_testC j ω).1 (X_testC j ω).2
        (#(symmDiff R1 R_det) : ℝ) / (#R1 : ℝ)) (atTop ×ˢ atTop) (𝓝 0) ∧
      Tendsto (fun mn : ℕ × ℕ ↦
        let R1 := wcsAlgFirstStepSet q w V (fun i : Fin (mn.2 + 1) ↦ Z_cal i ω)
          (fun j : Fin (mn.1 + 1) ↦ (X_testC j ω).1) (fun j ↦ (X_testC j ω).2)
        let R_det := bhRejectionSet q fun j : Fin (mn.1 + 1) ↦ weightedConformalPVal w V
          (fun i : Fin (mn.2 + 1) ↦ Z_cal i ω) (X_testC j ω).1 (X_testC j ω).2
        (#(symmDiff R1 R_det) : ℝ) / (#R_det : ℝ)) (atTop ×ˢ atTop) (𝓝 0)) ∧
    TendstoInMeasure (μ.prod unitIntervalMeasure) (fun mn (p : Ω × ℝ) ↦
        let R_det := bhRejectionSet q fun j : Fin (mn.1 + 1) ↦ weightedConformalPVal w V
          (fun i : Fin (mn.2 + 1) ↦ Z_cal i p.1) (X_testC j p.1).1 (X_testC j p.1).2
        let Rh := wcsAlgHomoSet q w V (fun i : Fin (mn.2 + 1) ↦ Z_cal i p.1)
          (fun j : Fin (mn.1 + 1) ↦ (X_testC j p.1).1) (fun j ↦ (X_testC j p.1).2) p.2
        (#(symmDiff R_det Rh) : ℝ) / (#R_det : ℝ)) (atTop ×ˢ atTop) 0 ∧
    (∀ᵐ ω ∂μ,
      Tendsto (fun mn : ℕ × ℕ ↦
        let R1 := wcsAlgFirstStepSet q w V (fun i : Fin (mn.2 + 1) ↦ Z_cal i ω)
          (fun j : Fin (mn.1 + 1) ↦ (X_testC j ω).1) (fun j ↦ (X_testC j ω).2)
        let R_tie := bhRejectionSet q fun j : Fin (mn.1 + 1) ↦ tieInclusiveConformalPVal w V
          (fun i : Fin (mn.2 + 1) ↦ Z_cal i ω) (X_testC j ω).1 (X_testC j ω).2
        (#(symmDiff R1 R_tie) : ℝ) / (#R1 : ℝ)) (atTop ×ˢ atTop) (𝓝 0)) := by
  have : IsProbabilityMeasure Q_XC :=
    ⟨by rw [← hX_map 0, Measure.map_apply (hX_meas 0) MeasurableSet.univ]; simp⟩
  have hU0 : ∀ᵐ ω ∂μ, ∀ j : ℕ, (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
    ae_of_all _ fun _ _ ↦ ⟨le_rfl, zero_le_one⟩
  have hU1 : ∀ᵐ ω ∂μ, ∀ j : ℕ, (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
    ae_of_all _ fun _ _ ↦ ⟨zero_le_one, le_rfl⟩
  let R1Fn (mn : ℕ × ℕ) (ω : Ω) := wcsAlgFirstStepSet q w V (fun i : Fin (mn.2 + 1) ↦ Z_cal i ω)
    (fun j : Fin (mn.1 + 1) ↦ (X_testC j ω).1) (fun j ↦ (X_testC j ω).2)
  let RdetFn (mn : ℕ × ℕ) (ω : Ω) := bhRejectionSet q fun j : Fin (mn.1 + 1) ↦
    weightedConformalPVal w V (fun i : Fin (mn.2 + 1) ↦ Z_cal i ω) (X_testC j ω).1 (X_testC j ω).2
  have h_tie_eq (ω : Ω) (mn : ℕ × ℕ) :
      bhRejectionSet q (fun j : Fin (mn.1 + 1) ↦ tieInclusiveConformalPVal w V
        (fun i : Fin (mn.2 + 1) ↦ Z_cal i ω) (X_testC j ω).1 (X_testC j ω).2) =
      bhRejectionSet q (fun j : Fin (mn.1 + 1) ↦ randWeightedConformalPVal w V
        (fun i : Fin (mn.2 + 1) ↦ Z_cal i ω) (X_testC j ω).1 (X_testC j ω).2 1) :=
    congrArg (bhRejectionSet q) <| funext fun j ↦ by
      rw [tieInclusiveConformalPVal_def, randWeightedConformalPVal_def,
        randWeightedPValFromScores_one_eq_tieInclusivePValFromScores]
  have h_ae1 := tendsto_card_symmDiff_firstStep_bh_div_ae h hM hwM hV hZ_cal hZ_map hZ_indep
    hX_meas hX_map hX_indep hU1 hq hex hleft
  have hm_0 := tendsto_card_symmDiff_firstStep_bh_div_m_ae h hM hwM hV hZ_cal hZ_map hZ_indep
    hX_meas hX_map hX_indep hU0 hq hex hleft
  have hm_1 := tendsto_card_symmDiff_firstStep_bh_div_m_ae h hM hwM hV hZ_cal hZ_map hZ_indep
    hX_meas hX_map hX_indep hU1 hq hex hleft
  have h_div1 := tendsto_card_firstStep_and_bh_div_m_ae h hM hwM hV hZ_cal hZ_map hZ_indep
    hX_meas hX_map hX_indep hU1 hq hex hleft
  obtain ⟨_, hfp, ht_pos, _⟩ :=
    asympNoTiePValLaw_singleton_threshold_eq_zero Q Q_XC hV hq hex hleft
  have hG_pos : 0 < asympNoTiePValCDF Q Q_XC V (asympNoTieBHThreshold Q Q_XC V q) :=
    pos_of_mul_pos_right (by linarith) hq.1.le
  have h_m_det : ∀ᵐ ω ∂μ, Tendsto (fun mn ↦ (#(symmDiff (R1Fn mn ω) (RdetFn mn ω)) : ℝ) /
      ((mn.1 + 1 : ℕ) : ℝ)) (atTop ×ˢ atTop) (𝓝 0) := by
    filter_upwards [hm_0, hm_1] with ω h0 h1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [add_zero] using h0.add h1) (fun _ ↦ div_nonneg (Nat.cast_nonneg _)
      (by positivity)) fun mn ↦ ?_
    rw [← add_div]; refine div_le_div_of_nonneg_right ?_ (by positivity)
    have hlo : RdetFn mn ω ⊆ bhRejectionSet q (fun j : Fin (mn.1 + 1) ↦
        randWeightedConformalPVal w V (fun i : Fin (mn.2 + 1) ↦ Z_cal i ω)
          (X_testC j ω).1 (X_testC j ω).2 0) :=
      bhRejectionSet_anti_pvalues (α := q) hq.1.le fun j ↦
        (rwPVal_sand h.weight_nonneg V _ _ _ ⟨le_rfl, zero_le_one⟩).2.2.2.2.1
    have hhi : bhRejectionSet q (fun j : Fin (mn.1 + 1) ↦ randWeightedConformalPVal w V
          (fun i : Fin (mn.2 + 1) ↦ Z_cal i ω) (X_testC j ω).1 (X_testC j ω).2 1) ⊆ RdetFn mn ω :=
      bhRejectionSet_anti_pvalues (α := q) hq.1.le fun j ↦
        (rwPVal_sand h.weight_nonneg V _ _ _ ⟨le_rfl, zero_le_one⟩).2.2.2.2.2
    have hsub : symmDiff (R1Fn mn ω) (RdetFn mn ω) ⊆
        symmDiff (R1Fn mn ω) (bhRejectionSet q fun j ↦ randWeightedConformalPVal w V
          (fun i : Fin (mn.2 + 1) ↦ Z_cal i ω) (X_testC j ω).1 (X_testC j ω).2 0) ∪
        symmDiff (R1Fn mn ω) (bhRejectionSet q fun j ↦ randWeightedConformalPVal w V
          (fun i : Fin (mn.2 + 1) ↦ Z_cal i ω) (X_testC j ω).1 (X_testC j ω).2 1) := fun j hj ↦ by
      rw [Finset.mem_symmDiff] at hj
      rw [Finset.mem_union, Finset.mem_symmDiff, Finset.mem_symmDiff]
      rcases hj with ⟨hj1, hjdet⟩ | ⟨hjdet, hj1⟩
      · exact Or.inr (Or.inl ⟨hj1, fun h1' ↦ hjdet (hhi h1')⟩)
      · exact Or.inl (Or.inr ⟨hlo hjdet, hj1⟩)
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have h_det_div_m : ∀ᵐ ω ∂μ, Tendsto (fun mn ↦ (#(RdetFn mn ω) : ℝ) / ((mn.1 + 1 : ℕ) : ℝ))
      (atTop ×ˢ atTop) (𝓝 (asympNoTiePValCDF Q Q_XC V (asympNoTieBHThreshold Q Q_XC V q))) := by
    filter_upwards [h_m_det, h_div1] with ω hmd ⟨hdR1, _⟩; exact tendsto_div_of_symmDiff_m hmd hdR1
  have h_det_ae : ∀ᵐ ω ∂μ,
      Tendsto (fun mn ↦ (#(symmDiff (R1Fn mn ω) (RdetFn mn ω)) : ℝ) / (#(R1Fn mn ω) : ℝ))
        (atTop ×ˢ atTop) (𝓝 0) ∧
      Tendsto (fun mn ↦ (#(symmDiff (R1Fn mn ω) (RdetFn mn ω)) : ℝ) / (#(RdetFn mn ω) : ℝ))
        (atTop ×ˢ atTop) (𝓝 0) := by
    filter_upwards [h_m_det, h_div1, h_det_div_m] with ω hmd ⟨hdR1, _⟩ hdDet
    exact tendsto_symmDiff_div_both hG_pos hmd hdR1 hdDet
  have him := (tendstoInMeasure_card_symmDiff_homo h hM hwM hV hZ_cal hZ_map hZ_indep
    hX_meas hX_map hX_indep hU1 hq hex hleft).1
  have hR1_m (mn : ℕ × ℕ) : Measurable (R1Fn mn) := measurable_wcsAlgFirstStepSet q
    h.measurable_weight hV (measurable_pi_iff.mpr fun i ↦ hZ_cal i)
    (measurable_pi_iff.mpr fun j ↦ measurable_fst.comp (hX_meas j))
    (measurable_pi_iff.mpr fun j ↦ measurable_snd.comp (hX_meas j))
  have hRd_m (mn : ℕ × ℕ) : Measurable (RdetFn mn) := measurable_bhRejectionSet q fun j ↦
    measurable_weightedConformalPVal h.measurable_weight hV (measurable_pi_iff.mpr fun i ↦ hZ_cal i)
      (measurable_fst.comp (hX_meas j)) (measurable_snd.comp (hX_meas j))
  refine ⟨h_det_ae, tendstoInMeasure_div_sandwich R1Fn RdetFn RdetFn RdetFn (fun mn p ↦
      wcsAlgHomoSet q w V (fun i : Fin (mn.2 + 1) ↦ Z_cal i p.1)
        (fun j : Fin (mn.1 + 1) ↦ (X_testC j p.1).1) (fun j ↦ (X_testC j p.1).2) p.2) hG_pos
      hR1_m hRd_m hRd_m (ae_of_all _ fun _ _ ↦ ⟨Subset.rfl, Subset.rfl⟩) him
      (h_div1.mono fun _ hω ↦ hω.1) h_det_div_m h_m_det h_m_det,
    h_ae1.mono fun ω hω ↦ hω.1.congr fun mn ↦ by simp [h_tie_eq]⟩

end DeterministicEquiv

/-! ### Section 4: Intended-domain joint witness for Proposition 3.4(i) and (ii) -/

section JointWitness

/-- Concrete `[Nontrivial]` covariate-shifted `Bool × ℝ` witness (`P ≠ Q`, `w true = 3/2`,
`w false = 1/2`, `Y ~ Unif[0, 1]`, `C ~ Unif[0, 1/2]`, `V _ y = y`, `q = 3/4`) verifying all
hypotheses and exact conclusions of both Proposition 3.4(i)
(`tendsto_prob_bh_eq_all_wcsAlg_fixed_m`)
and Proposition 3.4(ii) (`tendsto_card_symmDiff_firstStep_bh_div_ae`,
`tendstoInMeasure_card_symmDiff_homo`), with `t^* = 3/4` and `G_∞(t^*) = 1`. -/
theorem asymp_equiv_witness :
    let μ_B : Measure Bool :=
      (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false
    let μ_Y : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
    let P : Measure (Bool × ℝ) := μ_B.prod μ_Y
    let w : Bool → ℝ := fun b ↦ if b then 3 / 2 else 1 / 2
    let Q : Measure (Bool × ℝ) := P.withDensity (fun z ↦ ENNReal.ofReal (w z.1))
    let μ_C : Measure ℝ := (2 : ℝ≥0∞) • volume.restrict (Set.Icc (0 : ℝ) (1 / 2))
    let Q_XC : Measure (Bool × ℝ) := (Q.map Prod.fst).prod μ_C
    let V : Bool → ℝ → ℝ := fun _ y ↦ y
    let q : ℝ := 3 / 4
    let Ω₀ := ((ℕ → Bool × ℝ) × (ℕ → Bool × ℝ)) × (ℕ → ℝ)
    let μ : Measure Ω₀ :=
      ((Measure.infinitePi fun _ : ℕ ↦ P).prod (Measure.infinitePi fun _ : ℕ ↦ Q_XC)).prod
        (Measure.infinitePi fun _ : ℕ ↦ unitIntervalMeasure)
    let Z_cal : ℕ → Ω₀ → Bool × ℝ := fun i ω ↦ ω.1.1 i
    let X_testC : ℕ → Ω₀ → Bool × ℝ := fun j ω ↦ ω.1.2 j
    let U : ℕ → Ω₀ → ℝ := fun j ω ↦ ω.2 j
    P ≠ Q ∧ IsCovariateShift P Q w ∧ (∀ x, w x ≤ 3 / 2) ∧
      NullSingletonClass (P.map (Function.uncurry V)) ∧
      NullSingletonClass (Q.map (Function.uncurry V)) ∧
      asympNoTieBHThreshold Q Q_XC V q = 3 / 4 ∧ asympNoTiePValCDF Q Q_XC V (3 / 4) = 1 ∧
      (∀ m : ℕ,
        Tendsto (fun n : ℕ ↦ μ.real {ω : Ω₀ |
          let zc : Fin (n + 1) → Bool × ℝ := fun i ↦ Z_cal i ω
          let xt : Fin m → Bool := fun j ↦ (X_testC j ω).1
          let ct : Fin m → ℝ := fun j ↦ (X_testC j ω).2
          let pr : Fin m → ℝ := fun j ↦ randWeightedConformalPVal w V zc (xt j) (ct j) (U j ω)
          let R1 := wcsAlgFirstStepSet q w V zc xt ct
          bhRejectionSet q pr = R1 ∧ wcsAlgDtmSet q w V zc xt ct = R1 ∧
            wcsAlgHomoSet q w V zc xt ct (1 / 2) = R1}) atTop (𝓝 1)) ∧
      (∀ᵐ ω ∂μ,
        Tendsto (fun mn : ℕ × ℕ ↦
          let R1 := wcsAlgFirstStepSet q w V (fun i : Fin (mn.2 + 1) ↦ Z_cal i ω)
            (fun j : Fin (mn.1 + 1) ↦ (X_testC j ω).1) (fun j ↦ (X_testC j ω).2)
          let R_BH := bhRejectionSet q fun j : Fin (mn.1 + 1) ↦ randWeightedConformalPVal w V
            (fun i : Fin (mn.2 + 1) ↦ Z_cal i ω) (X_testC j ω).1 (X_testC j ω).2 (U j ω)
          (#(symmDiff R1 R_BH) : ℝ) / (#R1 : ℝ)) (atTop ×ˢ atTop) (𝓝 0)) ∧
      TendstoInMeasure (μ.prod unitIntervalMeasure) (fun mn (p : Ω₀ × ℝ) ↦
        let R_BH := bhRejectionSet q fun j : Fin (mn.1 + 1) ↦ randWeightedConformalPVal w V
          (fun i : Fin (mn.2 + 1) ↦ Z_cal i p.1) (X_testC j p.1).1 (X_testC j p.1).2 (U j p.1)
        let Rh := wcsAlgHomoSet q w V (fun i : Fin (mn.2 + 1) ↦ Z_cal i p.1)
          (fun j : Fin (mn.1 + 1) ↦ (X_testC j p.1).1) (fun j ↦ (X_testC j p.1).2) p.2
        (#(symmDiff R_BH Rh) : ℝ) / (#R_BH : ℝ)) (atTop ×ˢ atTop) 0 := by
  intro μ_B μ_Y P w Q μ_C Q_XC V q Ω₀ μ Z_cal X_testC U
  let ν_B : Measure Bool :=
    (3 / 4 : ℝ≥0∞) • Measure.dirac true + (1 / 4 : ℝ≥0∞) • Measure.dirac false
  have hμB_prob : IsProbabilityMeasure μ_B := ⟨by
    simp only [μ_B, add_apply, smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul,
      mul_one]; exact ENNReal.add_halves 1⟩
  have hνB_prob : IsProbabilityMeasure ν_B := ⟨by
    simp only [ν_B, add_apply, smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul,
      mul_one, ENNReal.div_add_div_same, show (3 : ℝ≥0∞) + 1 = 4 by norm_num]
    exact ENNReal.div_self (by norm_num) (by norm_num)⟩
  have hμY_prob : IsProbabilityMeasure μ_Y :=
    ⟨by simp only [μ_Y, Measure.restrict_apply_univ, Real.volume_Icc, sub_zero, ENNReal.ofReal_one]⟩
  have hμC_prob : IsProbabilityMeasure μ_C := ⟨by
    rw [show μ_C = (2 : ℝ≥0∞) • volume.restrict (Set.Icc (0 : ℝ) (1 / 2)) from rfl, smul_apply,
      Measure.restrict_apply_univ, Real.volume_Icc, sub_zero, smul_eq_mul,
      ENNReal.ofReal_div_of_pos zero_lt_two, ENNReal.ofReal_one, ENNReal.ofReal_ofNat, one_div]
    exact ENNReal.mul_inv_cancel two_ne_zero (by simp)⟩
  have hQ_eq : Q = ν_B.prod μ_Y := by
    refine (Measure.prod_eq fun s t hs ht ↦ ?_).symm
    change (P.withDensity fun z ↦ ENNReal.ofReal (w z.1)) (s ×ˢ t) = ν_B s * μ_Y t
    rw [withDensity_apply _ (hs.prod ht), ← lintegral_indicator (hs.prod ht)]
    have h_ind : (s ×ˢ t).indicator (fun z : Bool × ℝ ↦ ENNReal.ofReal (w z.1)) = fun z : Bool × ℝ ↦
        s.indicator (fun b ↦ ENNReal.ofReal (w b)) z.1 * t.indicator (fun _ ↦ (1 : ℝ≥0∞)) z.2 := by
      ext ⟨b, y⟩; by_cases hb : b ∈ s <;> by_cases hy : y ∈ t <;> simp [hb, hy]
    rw [h_ind]
    dsimp only
    rw [show P = μ_B.prod μ_Y from rfl,
      lintegral_prod_mul
        ((Measurable.of_discrete (f := w)).ennreal_ofReal.indicator hs).aemeasurable
        (measurable_const.indicator ht).aemeasurable,
      lintegral_indicator ht, lintegral_const, Measure.restrict_apply_univ, one_mul]
    congr 1
    simp only [μ_B, ν_B, lintegral_add_measure, lintegral_smul_measure, lintegral_dirac, add_apply,
      smul_apply, smul_eq_mul, Measure.dirac_apply' _ hs]
    have h32 : ENNReal.ofReal (w true) = 3 / 2 := by
      dsimp [w]; rw [ENNReal.ofReal_div_of_pos zero_lt_two]; norm_num
    have h12 : ENNReal.ofReal (w false) = 2⁻¹ := by
      dsimp [w]; rw [ENNReal.ofReal_div_of_pos zero_lt_two]; norm_num
    have hm1 : (2 : ℝ≥0∞)⁻¹ * (3 / 2) = 3 / 4 := by
      rw [div_eq_mul_inv, div_eq_mul_inv, mul_left_comm,
        ← ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top)]; norm_num
    have hm2 : (2 : ℝ≥0∞)⁻¹ * 2⁻¹ = 4⁻¹ := by
      rw [← ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top)]; norm_num
    by_cases h1 : true ∈ s <;> by_cases h2 : false ∈ s <;> simp [h1, h2, h32, h12, hm1, hm2]
  have hQ_prob : IsProbabilityMeasure Q := hQ_eq ▸ inferInstance
  have hQ_fst_prob : IsProbabilityMeasure (Q.map Prod.fst) :=
    ⟨by rw [Measure.map_apply measurable_fst MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hQXC_prob : IsProbabilityMeasure Q_XC := inferInstance
  have hcov : IsCovariateShift P Q w :=
    ⟨inferInstance, hQ_prob, Measurable.of_discrete, fun b ↦ by cases b <;> norm_num [w], rfl⟩
  have hP_ne_Q : P ≠ Q := fun hPQ ↦ by
    have hval := congrArg (fun m : Measure (Bool × ℝ) ↦ (m ({true} ×ˢ Set.univ)).toReal) hPQ
    rw [hQ_eq] at hval; have h_not_mem : false ∉ ({true} : Set Bool) := by simp
    simp only [P, Measure.prod_prod, measure_univ, mul_one, μ_B, ν_B, add_apply, smul_apply,
      Measure.dirac_apply' _ (MeasurableSet.singleton true),
      Set.indicator_of_mem (Set.mem_singleton true), Set.indicator_of_notMem h_not_mem,
      smul_eq_mul] at hval
    norm_num at hval
  have hV_meas : Measurable (Function.uncurry V) := measurable_snd
  have hP_map : P.map (Function.uncurry V) = μ_Y := by
    rw [show Function.uncurry V = Prod.snd from rfl, show P = μ_B.prod μ_Y from rfl,
      Measure.map_snd_prod, measure_univ, one_smul]
  have hQ_map : Q.map (Function.uncurry V) = μ_Y := by
    rw [show Function.uncurry V = Prod.snd from rfl, hQ_eq, Measure.map_snd_prod,
      measure_univ, one_smul]
  have hQXC_map : Q_XC.map (Function.uncurry V) = μ_C := by
    rw [show Function.uncurry V = Prod.snd from rfl, show Q_XC = (Q.map Prod.fst).prod μ_C from rfl,
      Measure.map_snd_prod, measure_univ, one_smul]
  have hnull_P : NullSingletonClass (P.map (Function.uncurry V)) :=
    ⟨fun v ↦ by
      rw [hP_map, show μ_Y = volume.restrict (Set.Icc (0 : ℝ) 1) from rfl,
        Measure.restrict_apply (measurableSet_singleton v)]
      exact measure_mono_null Set.inter_subset_left (measure_singleton v)⟩
  have hnull_Q : NullSingletonClass (Q.map (Function.uncurry V)) :=
    ⟨fun v ↦ by
      rw [hQ_map, show μ_Y = volume.restrict (Set.Icc (0 : ℝ) 1) from rfl,
        Measure.restrict_apply (measurableSet_singleton v)]
      exact measure_mono_null Set.inter_subset_left (measure_singleton v)⟩
  have hcdf_Q (y : ℝ) : cdf (Q.map (Function.uncurry V)) y =
      if y ≤ 0 then 0 else if y ≤ 1 then y else 1 := by
    rw [hQ_map, cdf_eq_real, Measure.real, show μ_Y = volume.restrict (Set.Icc (0 : ℝ) 1) from rfl,
      Measure.restrict_apply measurableSet_Iic]
    split_ifs with h0 h1
    · exact (ENNReal.toReal_eq_zero_iff _).mpr (Or.inl (measure_mono_null
        (fun _ ⟨hx1, hx2⟩ ↦ le_antisymm (hx1.trans h0) hx2.1) (measure_singleton 0)))
    · have hinter : Set.Iic y ∩ Set.Icc (0 : ℝ) 1 = Set.Icc (0 : ℝ) y := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]
        exact ⟨fun ⟨hx, hx0, _⟩ ↦ ⟨hx0, hx⟩, fun ⟨hx0, hx⟩ ↦ ⟨hx, hx0, hx.trans h1⟩⟩
      rw [hinter, Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal (by linarith)]
    · have hinter : Set.Iic y ∩ Set.Icc (0 : ℝ) 1 = Set.Icc (0 : ℝ) 1 := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]
        exact ⟨fun ⟨_, hx⟩ ↦ hx, fun hx ↦ ⟨hx.2.trans (le_of_not_ge h1), hx⟩⟩
      rw [hinter, Real.volume_Icc, sub_zero]; simp
  have hG_eq (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      asympNoTiePValCDF Q Q_XC V t = min (2 * t) 1 := by
    rw [asympNoTiePValCDF_def]
    have hm_set : MeasurableSet {y : ℝ | cdf (Q.map (Function.uncurry V)) y ≤ t} :=
      (monotone_cdf _).measurable measurableSet_Iic
    rw [show {p : Bool × ℝ | cdf (Q.map (Function.uncurry V)) (V p.1 p.2) ≤ t} =
        Prod.snd ⁻¹' {y : ℝ | cdf (Q.map (Function.uncurry V)) y ≤ t} from rfl,
      ← map_measureReal_apply measurable_snd hm_set, show Measure.map Prod.snd Q_XC = μ_C from
        hQXC_map, Measure.real,
      show μ_C = (2 : ℝ≥0∞) • volume.restrict (Set.Icc (0 : ℝ) (1 / 2)) from rfl,
      smul_apply, Measure.restrict_apply hm_set]
    have hinter : {y : ℝ | cdf (Q.map (Function.uncurry V)) y ≤ t} ∩ Set.Icc (0 : ℝ) (1 / 2) =
        Set.Icc (0 : ℝ) (min t (1 / 2)) := by
      ext y; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Icc, hcdf_Q y]
      refine ⟨fun ⟨hc, hy0, hy1⟩ ↦ ⟨hy0, le_min (by split_ifs at hc <;> linarith [ht.1]) hy1⟩,
        fun ⟨hy0, hm⟩ ↦ ⟨?_, hy0, hm.trans (min_le_right _ _)⟩⟩
      have := hm.trans (min_le_left _ _); split_ifs <;> linarith [ht.1]
    rw [hinter, Real.volume_Icc, sub_zero, smul_eq_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (le_min ht.1 (by norm_num))]
    norm_num [min_mul_of_nonneg, mul_min_of_nonneg]
  have hG_34 : asympNoTiePValCDF Q Q_XC V (3 / 4) = 1 := by
    rw [hG_eq (3 / 4) (by norm_num)]; norm_num
  have ht_star_eq : asympNoTieBHThreshold Q Q_XC V q = 3 / 4 := by
    rw [asympNoTieBHThreshold_eq_sSup_le_mul Q Q_XC V (by norm_num [q])]
    refine le_antisymm (csSup_le ⟨0, ⟨⟨le_rfl, zero_le_one⟩, by
        rw [asympNoTiePValCDF_def]; exact mul_nonneg (by norm_num [q]) measureReal_nonneg⟩⟩
      fun t ⟨ht, hle⟩ ↦ ?_) (le_csSup ⟨1, fun _ h ↦ h.1.2⟩ ⟨⟨by norm_num, by norm_num⟩, by
      rw [hG_34]; norm_num [q]⟩)
    rw [hG_eq t ht] at hle
    exact (hle.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num [q]))).trans_eq
      (by norm_num [q])
  have hex : ∃ t' ∈ Set.Ioc (0 : ℝ) 1, asympNoTieBHRatio Q Q_XC V t' < ENNReal.ofReal q :=
    ⟨1 / 2, by norm_num, by rw [asympNoTieBHRatio_lt_iff Q Q_XC V (by norm_num [q]) (by norm_num),
      hG_eq (1 / 2) (by norm_num)]; norm_num [q]⟩
  have hleft : ∀ ε > 0, ∃ t ∈ Set.Ioo (asympNoTieBHThreshold Q Q_XC V q - ε)
      (asympNoTieBHThreshold Q Q_XC V q), asympNoTieBHRatio Q Q_XC V t < ENNReal.ofReal q := by
    intro ε hε; rw [ht_star_eq]; set t := max (1 / 2 : ℝ) (3 / 4 - min (ε / 2) (1 / 8))
    have ht_lt : t < 3 / 4 := max_lt (by norm_num)
      (by linarith [lt_min (half_pos hε) (by norm_num : (0 : ℝ) < 1 / 8)])
    have ht_pos : 0 < t := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
    refine ⟨t, ⟨lt_of_lt_of_le (by linarith [min_le_left (ε / 2) (1 / 8)]) (le_max_right _ _),
      ht_lt⟩, ?_⟩
    rw [asympNoTieBHRatio_lt_iff Q Q_XC V (by norm_num [q]) ht_pos,
      hG_eq t ⟨ht_pos.le, ht_lt.le.trans (by norm_num)⟩,
      min_eq_right (by linarith [le_max_left (1 / 2 : ℝ) (3 / 4 - min (ε / 2) (1 / 8))]), mul_one]
    change t < (3 / 4 : ℝ); exact ht_lt
  have hμP : IsProbabilityMeasure (Measure.infinitePi fun _ : ℕ ↦ P) := inferInstance
  have hμXC : IsProbabilityMeasure (Measure.infinitePi fun _ : ℕ ↦ Q_XC) := inferInstance
  have hμU : IsProbabilityMeasure (Measure.infinitePi fun _ : ℕ ↦ unitIntervalMeasure) :=
    inferInstance
  have hμ_prob : IsProbabilityMeasure μ := inferInstance
  have hZ_meas (i : ℕ) : Measurable (Z_cal i) :=
    (measurable_pi_apply i).comp (measurable_fst.comp measurable_fst)
  have hX_meas (l : ℕ) : Measurable (X_testC l) :=
    (measurable_pi_apply l).comp (measurable_snd.comp measurable_fst)
  have hU_meas (j : ℕ) : Measurable (U j) := (measurable_pi_apply j).comp measurable_snd
  have hZ_map (i : ℕ) : μ.map (Z_cal i) = P := by
    change Measure.map ((fun ω : ℕ → Bool × ℝ ↦ ω i) ∘ (Prod.fst ∘ Prod.fst)) μ = P
    rw [← Measure.map_map (measurable_pi_apply i) (measurable_fst.comp measurable_fst),
      ← Measure.map_map measurable_fst measurable_fst]
    simp only [μ, Measure.map_fst_prod, measure_univ, one_smul, Measure.infinitePi_map_eval]
  have hX_map (l : ℕ) : μ.map (X_testC l) = Q_XC := by
    change Measure.map ((fun ω : ℕ → Bool × ℝ ↦ ω l) ∘ (Prod.snd ∘ Prod.fst)) μ = Q_XC
    rw [← Measure.map_map (measurable_pi_apply l) (measurable_snd.comp measurable_fst),
      ← Measure.map_map measurable_snd measurable_fst]
    simp only [μ, Measure.map_fst_prod, Measure.map_snd_prod, measure_univ, one_smul,
      Measure.infinitePi_map_eval]
  have hZ_iIndep : iIndepFun Z_cal μ := (iIndepFun_iff_map_fun_eq_infinitePi_map hZ_meas).mpr <| by
    simp_rw [hZ_map]; rw [show (fun ω : Ω₀ ↦ fun i ↦ Z_cal i ω) = Prod.fst ∘ Prod.fst from rfl,
      ← Measure.map_map measurable_fst measurable_fst, Measure.map_fst_prod, measure_univ, one_smul,
      Measure.map_fst_prod, measure_univ, one_smul]
  have hX_iIndep : iIndepFun X_testC μ :=
    (iIndepFun_iff_map_fun_eq_infinitePi_map hX_meas).mpr <| by
      simp_rw [hX_map]; rw [show (fun ω : Ω₀ ↦ fun l ↦ X_testC l ω) = Prod.snd ∘ Prod.fst from rfl,
        ← Measure.map_map measurable_snd measurable_fst, Measure.map_fst_prod, measure_univ,
        one_smul, Measure.map_snd_prod, measure_univ, one_smul]
  have hU_ae : ∀ᵐ ω ∂μ, ∀ j : ℕ, U j ω ∈ Set.Icc (0 : ℝ) 1 := by
    rw [ae_all_iff]; intro j
    have hU_map : μ.map (U j) = unitIntervalMeasure := by
      change Measure.map ((fun ω : ℕ → ℝ ↦ ω j) ∘ Prod.snd) μ = unitIntervalMeasure
      rw [← Measure.map_map (measurable_pi_apply j) measurable_snd]
      simp only [μ, Measure.map_snd_prod, measure_univ, one_smul, Measure.infinitePi_map_eval]
    refine ae_iff.mpr ?_
    rw [show {a : Ω₀ | U j a ∉ Set.Icc (0 : ℝ) 1} = U j ⁻¹' (Set.Icc (0 : ℝ) 1)ᶜ from rfl,
      ← Measure.map_apply (hU_meas j) measurableSet_Icc.compl, hU_map, unitIntervalMeasure_def,
      Measure.restrict_apply measurableSet_Icc.compl, Set.compl_inter_self, measure_empty]
  have h_fixed_m (m : ℕ) : Tendsto (fun n : ℕ ↦ μ.real {ω : Ω₀ |
      let zc : Fin (n + 1) → Bool × ℝ := fun i ↦ Z_cal i ω
      let xt : Fin m → Bool := fun j ↦ (X_testC j ω).1
      let ct : Fin m → ℝ := fun j ↦ (X_testC j ω).2
      let pr : Fin m → ℝ := fun j ↦ randWeightedConformalPVal w V zc (xt j) (ct j) (U j ω)
      let R1 := wcsAlgFirstStepSet q w V zc xt ct
      bhRejectionSet q pr = R1 ∧ wcsAlgDtmSet q w V zc xt ct = R1 ∧
        wcsAlgHomoSet q w V zc xt ct (1 / 2) = R1}) atTop (𝓝 1) := by
    have hind_12 : IndepFun (fun ω : Ω₀ ↦ ω.1.1) (fun ω : Ω₀ ↦ ω.1.2) μ :=
      indepFun_iff_measure_inter_preimage_eq_mul.mpr fun s t _ _ ↦ by
        rw [show (fun ω : Ω₀ ↦ ω.1.1) ⁻¹' s ∩ (fun ω : Ω₀ ↦ ω.1.2) ⁻¹' t =
              ((s ×ˢ t) ×ˢ Set.univ) from Set.ext fun ⟨⟨_, _⟩, _⟩ ↦
                ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2⟩, trivial⟩, fun ⟨⟨h1, h2⟩, _⟩ ↦ ⟨h1, h2⟩⟩,
          show (fun ω : Ω₀ ↦ ω.1.1) ⁻¹' s = ((s ×ˢ Set.univ) ×ˢ Set.univ) from
            Set.ext fun ⟨⟨_, _⟩, _⟩ ↦ ⟨fun h1 ↦ ⟨⟨h1, trivial⟩, trivial⟩, fun ⟨⟨h1, _⟩, _⟩ ↦ h1⟩,
          show (fun ω : Ω₀ ↦ ω.1.2) ⁻¹' t = ((Set.univ ×ˢ t) ×ˢ Set.univ) from
            Set.ext fun ⟨⟨_, _⟩, _⟩ ↦ ⟨fun h2 ↦ ⟨⟨trivial, h2⟩, trivial⟩, fun ⟨⟨_, h2⟩, _⟩ ↦ h2⟩,
          Measure.prod_prod, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod,
          Measure.prod_prod, Measure.prod_prod]; simp [measure_univ]
    have hind_cal_test : IndepFun (fun ω i ↦ Z_cal i ω)
        (fun ω (j : Fin m) ↦ ((X_testC j ω).1, (X_testC j ω).2)) μ :=
      hind_12.comp (f := fun ω : Ω₀ ↦ ω.1.1) (g := fun ω : Ω₀ ↦ ω.1.2) (φ := id)
        (ψ := fun x (j : Fin m) ↦ ((x j).1, (x j).2)) measurable_id
        (measurable_pi_iff.mpr fun j ↦
          (measurable_fst.comp (measurable_pi_apply (j : ℕ))).prodMk
            (measurable_snd.comp (measurable_pi_apply (j : ℕ))))
    have hall := tendsto_prob_bh_eq_all_wcsAlg_fixed_m hcov (by norm_num : (0 : ℝ) < 3 / 2)
      (fun b ↦ by cases b <;> norm_num [w]) hV_meas hZ_meas hZ_map hZ_iIndep
      (X_test := fun j ω ↦ (X_testC j ω).1) (fun j ↦ measurable_fst.comp (hX_meas j))
      (c_test := fun j ω ↦ (X_testC j ω).2) (fun j ↦ measurable_snd.comp (hX_meas j)) hind_cal_test
      (hU_ae.mono fun _ hω j ↦ hω j) (ξ₀ := fun _ ↦ (1 / 2 : ℝ))
      (ae_of_all _ fun _ ↦ ⟨by norm_num, by norm_num⟩) (ξ := fun _ _ ↦ (1 : ℝ))
      (ae_of_all _ fun _ _ ↦ ⟨zero_le_one, le_rfl⟩) (q := q)
      (by dsimp only [q]; exact ⟨by norm_num, by norm_num⟩)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hall tendsto_const_nhds
      (fun n ↦ measureReal_mono fun ω ⟨h1, h2, h3, _⟩ ↦ ⟨h1, h2, h3⟩) (fun _ ↦ measureReal_le_one)
  refine ⟨hP_ne_Q, hcov, fun b ↦ by cases b <;> norm_num [w], hnull_P, hnull_Q, ht_star_eq, hG_34,
    h_fixed_m,
    (tendsto_card_symmDiff_firstStep_bh_div_ae hcov (by norm_num : (0 : ℝ) < 3 / 2)
      (fun b ↦ by cases b <;> norm_num [w]) hV_meas hZ_meas hZ_map (fun _ _ hij ↦
        hZ_iIndep.indepFun hij) hX_meas hX_map (fun _ _ hlr ↦ hX_iIndep.indepFun hlr) hU_ae
      (by norm_num [q]) hex hleft).mono fun _ hω ↦ hω.1,
    (tendstoInMeasure_card_symmDiff_homo hcov (by norm_num : (0 : ℝ) < 3 / 2)
      (fun b ↦ by cases b <;> norm_num [w]) hV_meas hZ_meas hZ_map (fun _ _ hij ↦
        hZ_iIndep.indepFun hij) hX_meas hX_map (fun _ _ hlr ↦ hX_iIndep.indepFun hlr) hU_ae
      (by norm_num [q]) hex hleft).2⟩

end JointWitness

end Papers.arxiv_2307_09291
