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

public import Papers.arxiv_2307_09291.WeightedULLN
public import Papers.arxiv_2307_09291.WeightedBH

import Mathlib.Probability.ConditionalProbability
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.StrongLaw

/-!
# Storey BH Threshold, Asymptotic P-Value Law, and Empirical P-Value CDF Convergence

Foundational asymptotic Benjamini--Hochberg building blocks for Jin and Candès
(`arXiv:2307.09291v1`), formalized under standard Lean axioms:

1. **Storey BH threshold representation (`\eqref{eq:BH_hat_tau}`, `appendix.tex:524-526`)**:
   equivalence of `storeyBHThreshold` with `bhThreshold (Fin m) q (bhCount q p)` and filter
   characterization of `bhRejectionSet`.
2. **Asymptotic p-value law and Lemma B.2 (`\label{lem:tau_conv}`, `appendix.tex:694-703`)**:
   `asympPValLaw`, `asympPValCDF`, sufficient conditions for `NullSingletonClass`, and uniform
   almost-sure empirical CDF convergence `tendsto_sSup_bhEmpiricalCDF_ae`.
3. **Necessity of atomlessness in Lemma B.2 (`tau_conv_atom_counterexample`)**:
   explicit covariate-shifted `Bool × ℝ` model (`P ≠ Q`, constant threshold `C ≡ 1 / 2`) where
   `asympPValLaw` has a point mass at `1 / 2` and uniform empirical CDF convergence on `[0, 1]`
   fails on a positive-probability event for all `(m, n)`.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set Statistics
open scoped ENNReal Finset Topology

namespace Papers.arxiv_2307_09291

/-! ### Section 1: Storey Benjamini--Hochberg threshold representation -/

section StoreyBH

/-- Storey threshold representation of the Benjamini--Hochberg procedure (`\eqref{eq:BH_hat_tau}`,
`appendix.tex:524-526`). -/
noncomputable def storeyBHThreshold {m : ℕ} (q : ℝ) (p : Fin m → ℝ) : ℝ :=
  sSup {t : ℝ | t ∈ Set.Icc 0 1 ∧
    (m : ℝ) * t ≤ q * ∑ j : Fin m, if p j ≤ t then (1 : ℝ) else 0}

theorem storeyBHThreshold_def {m : ℕ} (q : ℝ) (p : Fin m → ℝ) :
    storeyBHThreshold q p =
      sSup {t : ℝ | t ∈ Set.Icc 0 1 ∧
        (m : ℝ) * t ≤ q * ∑ j : Fin m, if p j ≤ t then (1 : ℝ) else 0} := by rfl

private lemma sum_ite_le_eq_card_filter {m : ℕ} (p : Fin m → ℝ) (t : ℝ) :
    (∑ j : Fin m, if p j ≤ t then (1 : ℝ) else 0) =
      (#(@Finset.filter (Fin m) (fun j ↦ p j ≤ t) (Classical.decPred _) Finset.univ) : ℝ) := by
  classical
  simp [Finset.sum_boole]

/-- Equivalence between Storey's threshold `storeyBHThreshold q p` and the step-up threshold
`bhThreshold (Fin m) q (bhCount q p)` for `0 < m` and `q ∈ (0, 1]`. -/
theorem storeyBHThreshold_eq_bhThreshold_bhCount {m : ℕ} (hm : 0 < m)
    {q : ℝ} (hq : q ∈ Set.Ioc (0 : ℝ) 1) (p : Fin m → ℝ) :
    storeyBHThreshold q p = bhThreshold (Fin m) q (bhCount q p) := by
  classical
  rw [storeyBHThreshold_def]
  set S : Set ℝ := {t : ℝ | t ∈ Set.Icc 0 1 ∧
    (m : ℝ) * t ≤ q * ∑ j : Fin m, if p j ≤ t then (1 : ℝ) else 0}
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have h_bdd : BddAbove S := ⟨1, fun _ ht ↦ ht.1.2⟩
  have h_mem : bhThreshold (Fin m) q (bhCount q p) ∈ S := by
    have hk_le : bhCount q p ≤ m := by
      simpa [bhCount_def] using stepUpCount_le_card (bhThreshold (Fin m) q) p
    refine ⟨⟨bhThreshold_nonneg (Fin m) hq.1.le _, bhThreshold_le_one (Fin m) hq.2
      (by simpa using hk_le)⟩, ?_⟩
    rw [sum_ite_le_eq_card_filter]
    have hmul : (m : ℝ) * bhThreshold (Fin m) q (bhCount q p) = q * (bhCount q p : ℝ) := by
      rw [bhThreshold_def, Fintype.card_fin]
      field_simp [hm_pos.ne']
    rw [hmul]
    rcases Nat.eq_zero_or_pos (bhCount q p) with hk0 | hk_pos
    · simp only [hk0, Nat.cast_zero, mul_zero]
      exact mul_nonneg hq.1.le (Nat.cast_nonneg _)
    · have hcard : bhCount q p ≤ #(@Finset.filter (Fin m)
          (fun j ↦ p j ≤ bhThreshold (Fin m) q (bhCount q p))
          (Classical.decPred _) Finset.univ) := by
        have h1 := stepUpCount_le_card_filter_of_pos (bhThreshold (Fin m) q) p
          (by simpa [bhCount_def] using hk_pos)
        rw [← bhCount_def] at h1
        convert h1 using 2
      exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hcard) hq.1.le
  refine le_antisymm (csSup_le ⟨_, h_mem⟩ fun t ht ↦ ?_) (le_csSup h_bdd h_mem)
  rw [Set.mem_ofPred_eq, sum_ite_le_eq_card_filter] at ht
  set k := #(@Finset.filter (Fin m) (fun j ↦ p j ≤ t) (Classical.decPred _) Finset.univ)
  rcases Nat.eq_zero_or_pos k with hk0 | hk_pos
  · have ht0 : t ≤ 0 := nonpos_of_mul_nonpos_right (by simpa [hk0] using ht.2) hm_pos
    exact (le_antisymm ht0 ht.1.1).trans_le (bhThreshold_nonneg (Fin m) hq.1.le _)
  · have ht_le : t ≤ bhThreshold (Fin m) q k := by
      rw [bhThreshold_def, Fintype.card_fin, le_div_iff₀ hm_pos, mul_comm t]
      exact ht.2
    have hk_le_m : k ≤ Fintype.card (Fin m) := Finset.card_le_univ _
    have hk_card : k ≤ #(@Finset.filter (Fin m) (fun j ↦ p j ≤ bhThreshold (Fin m) q k)
        (Classical.decPred _) Finset.univ) :=
      Finset.card_le_card fun j hj ↦ by
        rw [Finset.mem_filter] at hj ⊢
        exact ⟨hj.1, hj.2.trans ht_le⟩
    have hk_bh : k ≤ bhCount q p := by
      rw [bhCount_def]
      exact le_stepUpCount_of_le_card_filter (bhThreshold (Fin m) q) p hk_pos hk_le_m hk_card
    exact ht_le.trans (monotone_bhThreshold (Fin m) hq.1.le hk_bh)

/-- Rejection set equivalence `\cR = {j : p_j ≤ \hat\tau}` (`appendix.tex:523-525`). -/
theorem bhRejectionSet_eq_filter_storeyBHThreshold {m : ℕ}
    {q : ℝ} (hq : q ∈ Set.Ioc (0 : ℝ) 1) (p : Fin m → ℝ) :
    bhRejectionSet q p =
      @Finset.filter (Fin m) (fun j ↦ p j ≤ storeyBHThreshold q p)
        (Classical.decPred _) Finset.univ := by
  classical
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · ext j; exact Fin.elim0 j
  · rw [storeyBHThreshold_eq_bhThreshold_bhCount hm hq p, bhRejectionSet_def, stepUpSet_def,
      ← bhCount_def]
    split_ifs with hk0
    · symm
      rw [Finset.filter_eq_empty_iff]
      intro j _ hpj
      rw [hk0, bhThreshold_def, Nat.cast_zero, mul_zero, zero_div] at hpj
      have h1 : 0 < bhThreshold (Fin m) q 1 := by
        rw [bhThreshold_def, Fintype.card_fin, Nat.cast_one, mul_one]
        exact div_pos hq.1 (Nat.cast_pos.mpr hm)
      have hj_mem : j ∈ @Finset.filter (Fin m) (fun i ↦ p i ≤ bhThreshold (Fin m) q 1)
          (Classical.decPred _) Finset.univ :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ j, hpj.trans h1.le⟩
      have h_pos : 1 ≤ bhCount q p := by
        rw [bhCount_def]
        exact le_stepUpCount_of_le_card_filter (bhThreshold (Fin m) q) p le_rfl
          (by rw [Fintype.card_fin]; exact hm) (Finset.card_pos.mpr ⟨j, hj_mem⟩)
      omega
    · rfl

/-- Exact step-up identity `(m : ℝ) * storeyBHThreshold q p = q * (#(bhRejectionSet q p) : ℝ)`. -/
theorem mul_storeyBHThreshold_eq_mul_card_bhRejectionSet {m : ℕ} (hm : 0 < m)
    {q : ℝ} (hq : q ∈ Set.Ioc (0 : ℝ) 1) (p : Fin m → ℝ) :
    (m : ℝ) * storeyBHThreshold q p = q * (#(bhRejectionSet q p) : ℝ) := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  rw [storeyBHThreshold_eq_bhThreshold_bhCount hm hq p, bhThreshold_def, Fintype.card_fin,
    card_bhRejectionSet hq.1.le p]
  field_simp [hm_ne]

theorem storeyBHThreshold_nonneg {m : ℕ} {q : ℝ} (hq : q ∈ Set.Ioc (0 : ℝ) 1)
    (p : Fin m → ℝ) : 0 ≤ storeyBHThreshold q p := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [storeyBHThreshold_def]
    have hS : {t : ℝ | t ∈ Set.Icc 0 1 ∧
        ((0 : ℕ) : ℝ) * t ≤ q * ∑ j : Fin 0, if p j ≤ t then (1 : ℝ) else 0} = Set.Icc 0 1 := by
      ext t; simp
    rw [hS, csSup_Icc zero_le_one]
    exact zero_le_one
  · rw [storeyBHThreshold_eq_bhThreshold_bhCount hm hq p]
    exact bhThreshold_nonneg (Fin m) hq.1.le _

theorem storeyBHThreshold_le_one {m : ℕ} {q : ℝ} (hq : q ∈ Set.Ioc (0 : ℝ) 1)
    (p : Fin m → ℝ) : storeyBHThreshold q p ≤ 1 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [storeyBHThreshold_def]
    have hS : {t : ℝ | t ∈ Set.Icc 0 1 ∧
        ((0 : ℕ) : ℝ) * t ≤ q * ∑ j : Fin 0, if p j ≤ t then (1 : ℝ) else 0} = Set.Icc 0 1 := by
      ext t; simp
    rw [hS, csSup_Icc zero_le_one]
  · rw [storeyBHThreshold_eq_bhThreshold_bhCount hm hq p]
    exact bhThreshold_le_one (Fin m) hq.2 (by
      simpa [bhCount_def] using stepUpCount_le_card (bhThreshold (Fin m) q) p)

theorem le_storeyBHThreshold_of_le {m : ℕ} {q : ℝ} (p : Fin m → ℝ) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hle : (m : ℝ) * t ≤ q * ∑ j : Fin m, if p j ≤ t then (1 : ℝ) else 0) :
    t ≤ storeyBHThreshold q p := by
  rw [storeyBHThreshold_def]
  exact le_csSup ⟨1, fun _ hs ↦ hs.1.2⟩ ⟨ht, hle⟩

/-- Exact formula for `selectiveFDP (bhRejectionSet q p) H0` when
`0 < storeyBHThreshold q p`. -/
theorem selectiveFDP_bhRejectionSet_eq_of_storeyBHThreshold_pos {m : ℕ} (hm : 0 < m)
    {q : ℝ} (hq : q ∈ Set.Ioc (0 : ℝ) 1) (p : Fin m → ℝ) (H0 : Finset (Fin m))
    (hpos : 0 < storeyBHThreshold q p) :
    selectiveFDP (bhRejectionSet q p) H0 =
      q * (((m : ℝ)⁻¹ * ∑ j : Fin m,
        if p j ≤ storeyBHThreshold q p ∧ j ∈ H0 then (1 : ℝ) else 0) /
        storeyBHThreshold q p) := by
  classical
  have hmul := mul_storeyBHThreshold_eq_mul_card_bhRejectionSet hm hq p
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hcard_pos : (0 : ℝ) < (#(bhRejectionSet q p) : ℝ) := by
    by_contra hle
    push Not at hle
    have h0 : (m : ℝ) * storeyBHThreshold q p ≤ 0 := by
      rw [hmul]; exact mul_nonpos_of_nonneg_of_nonpos hq.1.le hle
    linarith [mul_pos hm_pos hpos]
  have h1_le : (1 : ℝ) ≤ (#(bhRejectionSet q p) : ℝ) := by
    have hnat : 1 ≤ #(bhRejectionSet q p) := Nat.cast_pos.mp hcard_pos
    exact_mod_cast hnat
  rw [selectiveFDP_def, max_eq_left h1_le]
  have hinter : (#(bhRejectionSet q p ∩ H0) : ℝ) =
      ∑ j : Fin m, if p j ≤ storeyBHThreshold q p ∧ j ∈ H0 then (1 : ℝ) else 0 := by
    rw [bhRejectionSet_eq_filter_storeyBHThreshold hq p, Finset.sum_boole]
    congr 1
    exact Finset.card_bij (fun j _ ↦ j) (fun _ hj ↦ by simpa using hj)
      (fun _ _ _ _ h ↦ h) (fun j hj ↦ ⟨j, by simpa using hj, rfl⟩)
  rw [hinter]
  have hcard_eq : (#(bhRejectionSet q p) : ℝ) = (m : ℝ) * storeyBHThreshold q p / q := by
    field_simp [hq.1.ne']; linarith
  rw [hcard_eq]
  field_simp [hq.1.ne', hm_pos.ne', hpos.ne']

end StoreyBH

/-! ### Section 2: Asymptotic p-value law and Lemma B.2 -/

section AsympPValLawAndLemmaB2

variable {𝒳 𝒴 Ω : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [MeasurableSpace Ω]

/-- Asymptotic law of `F(V(X_{n+j}, C_{n+j}), U_j)` under `Q_XYC × Unif([0, 1])`
(`appendix.tex:112-132, 698-702`). -/
noncomputable def asympPValLaw (Q : Measure (𝒳 × 𝒴)) (Q_XYC : Measure ((𝒳 × 𝒴) × 𝒴))
    (V : 𝒳 → 𝒴 → ℝ) : Measure ℝ :=
  (Q_XYC.prod unitIntervalMeasure).map
    (fun p ↦ limitWeightedPValCDF Q V (V p.1.1.1 p.1.2) p.2)

theorem asympPValLaw_def (Q : Measure (𝒳 × 𝒴)) (Q_XYC : Measure ((𝒳 × 𝒴) × 𝒴))
    (V : 𝒳 → 𝒴 → ℝ) :
    asympPValLaw Q Q_XYC V =
      (Q_XYC.prod unitIntervalMeasure).map
        (fun p ↦ limitWeightedPValCDF Q V (V p.1.1.1 p.1.2) p.2) := by rfl

/-- Asymptotic cumulative distribution function `ℙ(F(V(X_{n+j}, C_{n+j}), U_j) ≤ t)`
(`appendix.tex:112, 699`). -/
noncomputable def asympPValCDF (Q : Measure (𝒳 × 𝒴)) (Q_XYC : Measure ((𝒳 × 𝒴) × 𝒴))
    (V : 𝒳 → 𝒴 → ℝ) (t : ℝ) : ℝ :=
  (Q_XYC.prod unitIntervalMeasure).real
    {p | limitWeightedPValCDF Q V (V p.1.1.1 p.1.2) p.2 ≤ t}

theorem asympPValCDF_def (Q : Measure (𝒳 × 𝒴)) (Q_XYC : Measure ((𝒳 × 𝒴) × 𝒴))
    (V : 𝒳 → 𝒴 → ℝ) (t : ℝ) :
    asympPValCDF Q Q_XYC V t =
      (Q_XYC.prod unitIntervalMeasure).real
        {p | limitWeightedPValCDF Q V (V p.1.1.1 p.1.2) p.2 ≤ t} := by rfl

theorem measurable_asympPValFun (Q : Measure (𝒳 × 𝒴)) [IsFiniteMeasure Q]
    {V : 𝒳 → 𝒴 → ℝ} (hV : Measurable (Function.uncurry V)) :
    Measurable fun p : ((𝒳 × 𝒴) × 𝒴) × ℝ ↦
      limitWeightedPValCDF Q V (V p.1.1.1 p.1.2) p.2 := by
  have hv : Measurable fun p : ((𝒳 × 𝒴) × 𝒴) × ℝ ↦ V p.1.1.1 p.1.2 :=
    hV.comp ((measurable_fst.comp (measurable_fst.comp measurable_fst)).prodMk
      (measurable_snd.comp measurable_fst))
  exact (measurable_limitWeightedPValCDF Q V hV).comp (hv.prodMk measurable_snd)

theorem isProbabilityMeasure_asympPValLaw (Q : Measure (𝒳 × 𝒴)) [IsFiniteMeasure Q]
    (Q_XYC : Measure ((𝒳 × 𝒴) × 𝒴)) [IsProbabilityMeasure Q_XYC]
    {V : 𝒳 → 𝒴 → ℝ} (hV : Measurable (Function.uncurry V)) :
    IsProbabilityMeasure (asympPValLaw Q Q_XYC V) := by
  rw [asympPValLaw_def]
  exact (Measure.isProbabilityMeasure_map_iff
    (measurable_asympPValFun Q hV).aemeasurable).mpr inferInstance

theorem asympPValCDF_eq_cdf (Q : Measure (𝒳 × 𝒴)) [IsFiniteMeasure Q]
    (Q_XYC : Measure ((𝒳 × 𝒴) × 𝒴)) [IsProbabilityMeasure Q_XYC]
    {V : 𝒳 → 𝒴 → ℝ} (hV : Measurable (Function.uncurry V)) (t : ℝ) :
    asympPValCDF Q Q_XYC V t = cdf (asympPValLaw Q Q_XYC V) t := by
  rw [asympPValCDF_def, asympPValLaw_def,
    Measure.cdf_map _ _ (measurable_asympPValFun Q hV).aemeasurable t]
  rfl

theorem monotone_asympPValCDF (Q : Measure (𝒳 × 𝒴)) (Q_XYC : Measure ((𝒳 × 𝒴) × 𝒴))
    [IsFiniteMeasure Q_XYC] (V : 𝒳 → 𝒴 → ℝ) :
    Monotone (asympPValCDF Q Q_XYC V) :=
  fun _ _ hst ↦ measureReal_mono fun _ hp ↦ le_trans hp hst

theorem asympPValCDF_nonneg (Q : Measure (𝒳 × 𝒴)) (Q_XYC : Measure ((𝒳 × 𝒴) × 𝒴))
    (V : 𝒳 → 𝒴 → ℝ) (t : ℝ) :
    0 ≤ asympPValCDF Q Q_XYC V t := by
  rw [asympPValCDF_def]; exact measureReal_nonneg

theorem asympPValCDF_le_one (Q : Measure (𝒳 × 𝒴)) (Q_XYC : Measure ((𝒳 × 𝒴) × 𝒴))
    [IsProbabilityMeasure Q_XYC] (V : 𝒳 → 𝒴 → ℝ) (t : ℝ) :
    asympPValCDF Q Q_XYC V t ≤ 1 := by
  rw [asympPValCDF_def]; exact measureReal_le_one

private lemma unitIntervalMeasure_pit_singleton_eq_zero (ν : Measure ℝ) [IsFiniteMeasure ν]
    (v t : ℝ) (h : ¬ (ν {v} = 0 ∧ ν.real (Iio v) = t)) :
    unitIntervalMeasure {u : ℝ | ν.real (Iio v) + u * ν.real {v} = t} = 0 := by
  rw [unitIntervalMeasure_def, Measure.restrict_apply' measurableSet_Icc]
  by_cases h0 : ν.real {v} = 0
  · have hv0 : ν {v} = 0 := (measureReal_eq_zero_iff (measure_ne_top ν {v})).mp h0
    have hne : ν.real (Iio v) ≠ t := fun ht ↦ h ⟨hv0, ht⟩
    have hempty : {u : ℝ | ν.real (Iio v) + u * ν.real {v} = t} ∩ Icc 0 1 = ∅ := by
      ext u; simp [h0, hne]
    rw [hempty, measure_empty]
  · refine measure_mono_null (s := _) (t := {(t - ν.real (Iio v)) / ν.real {v}}) ?_
      (measure_singleton _)
    rintro u ⟨hu, _⟩
    simp only [mem_ofPred_eq] at hu
    rw [mem_singleton_iff, eq_div_iff h0]
    linarith

private lemma asympPValLaw_singleton_le_measure_plateau (Q : Measure (𝒳 × 𝒴))
    [IsProbabilityMeasure Q] (Q_XYC : Measure ((𝒳 × 𝒴) × 𝒴)) [IsProbabilityMeasure Q_XYC]
    {V : 𝒳 → 𝒴 → ℝ} (hV : Measurable (Function.uncurry V)) (t : ℝ) :
    let ν_Y := Q.map (Function.uncurry V)
    let ν_C := Q_XYC.map (fun p ↦ V p.1.1 p.2)
    (asympPValLaw Q Q_XYC V) {t} ≤ ν_C {v : ℝ | ν_Y {v} = 0 ∧ ν_Y.real (Iio v) = t} := by
  intro ν_Y ν_C
  have hν_Y : IsProbabilityMeasure ν_Y :=
    (Measure.isProbabilityMeasure_map_iff hV.aemeasurable).mpr inferInstance
  have hV_C : Measurable fun p : (𝒳 × 𝒴) × 𝒴 ↦ V p.1.1 p.2 :=
    hV.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  have hν_C : IsProbabilityMeasure ν_C :=
    (Measure.isProbabilityMeasure_map_iff hV_C.aemeasurable).mpr inferInstance
  have hpit_meas : Measurable fun q : ℝ × ℝ ↦ ν_Y.real (Iio q.1) + q.2 * ν_Y.real {q.1} := by
    have h1 : Monotone fun x ↦ ν_Y.real (Iio x) := fun _ _ h ↦ measureReal_mono (Iio_subset_Iio h)
    have h2 : Monotone fun x ↦ ν_Y.real (Iic x) :=
      fun _ _ h ↦ measureReal_mono (Iic_subset_Iic.mpr h)
    have h_eq (x : ℝ) : ν_Y.real {x} = ν_Y.real (Iic x) - ν_Y.real (Iio x) := by
      rw [← Iio_union_right, measureReal_union
        (Set.disjoint_iff.mpr fun _ ⟨ha, hb⟩ ↦ ha.ne hb) (measurableSet_singleton x)]
      ring
    simp_rw [h_eq]
    exact (h1.measurable.comp measurable_fst).add
      (measurable_snd.mul ((h2.measurable.comp measurable_fst).sub
        (h1.measurable.comp measurable_fst)))
  have h_map : asympPValLaw Q Q_XYC V =
      (ν_C.prod unitIntervalMeasure).map
        (fun q : ℝ × ℝ ↦ ν_Y.real (Iio q.1) + q.2 * ν_Y.real {q.1}) := by
    have hprod : (Q_XYC.prod unitIntervalMeasure).map (Prod.map (fun p ↦ V p.1.1 p.2) id) =
        ν_C.prod unitIntervalMeasure :=
      (MeasurePreserving.prod ⟨hV_C, rfl⟩ (MeasurePreserving.id _)).map_eq
    rw [asympPValLaw_def, ← hprod, Measure.map_map hpit_meas (hV_C.prodMap measurable_id)]
    congr 1; ext p
    simp only [Function.comp_apply, ν_Y, limitWeightedPValCDF_def,
      map_measureReal_apply hV measurableSet_Iio,
      map_measureReal_apply hV (measurableSet_singleton _)]
    rfl
  rw [h_map, Measure.map_apply hpit_meas (measurableSet_singleton t),
    Measure.prod_apply (hpit_meas (measurableSet_singleton t))]
  set S : Set ℝ := {v : ℝ | ν_Y {v} = 0 ∧ ν_Y.real (Iio v) = t}
  have hS_meas : MeasurableSet S := by
    have h_zero : {v : ℝ | ν_Y {v} = 0} = {v : ℝ | ν_Y.real (Iic v) = ν_Y.real (Iio v)} := by
      ext v
      have h_add : ν_Y.real (Iio v) + ν_Y.real {v} = ν_Y.real (Iic v) := by
        rw [← measureReal_union (Set.disjoint_iff.mpr fun _ ⟨ha, hb⟩ ↦ ha.ne hb)
          (measurableSet_singleton v), Iio_union_right]
      simp only [mem_ofPred_eq]
      rw [← measureReal_eq_zero_iff (measure_ne_top ν_Y {v})]
      exact ⟨fun hv ↦ by linarith, fun hv ↦ by linarith⟩
    change MeasurableSet ({v : ℝ | ν_Y {v} = 0} ∩ {v : ℝ | ν_Y.real (Iio v) = t})
    rw [h_zero]
    have h1 : Monotone fun x ↦ ν_Y.real (Iio x) := fun _ _ h ↦ measureReal_mono (Iio_subset_Iio h)
    have h2 : Monotone fun x ↦ ν_Y.real (Iic x) :=
      fun _ _ h ↦ measureReal_mono (Iic_subset_Iic.mpr h)
    exact (measurableSet_eq_fun h2.measurable h1.measurable).inter
      (measurableSet_eq_fun h1.measurable measurable_const)
  calc
    (∫⁻ v, unitIntervalMeasure
        (Prod.mk v ⁻¹' ((fun q : ℝ × ℝ ↦ ν_Y.real (Iio q.1) + q.2 * ν_Y.real {q.1}) ⁻¹' {t}))
        ∂ν_C)
      ≤ ∫⁻ v, S.indicator 1 v ∂ν_C := by
        refine lintegral_mono fun v ↦ ?_
        by_cases hv : v ∈ S
        · simp only [hv, indicator_of_mem, Pi.one_apply]
          exact prob_le_one
        · simp only [hv, not_false_eq_true, indicator_of_notMem]
          exact (unitIntervalMeasure_pit_singleton_eq_zero ν_Y v t hv).le
    _ = ν_C S := lintegral_indicator_one hS_meas

/-- Sufficient condition for `NullSingletonClass (asympPValLaw Q Q_XYC V)` when the test threshold
score law `Q_XYC.map (V_C)` is absolutely continuous with respect to `Q.map V`. -/
theorem nullSingletonClass_asympPValLaw_of_absolutelyContinuous
    (Q : Measure (𝒳 × 𝒴)) [IsProbabilityMeasure Q]
    (Q_XYC : Measure ((𝒳 × 𝒴) × 𝒴)) [IsProbabilityMeasure Q_XYC]
    {V : 𝒳 → 𝒴 → ℝ} (hV : Measurable (Function.uncurry V))
    (hac : Q_XYC.map (fun p ↦ V p.1.1 p.2) ≪ Q.map (Function.uncurry V)) :
    NullSingletonClass (asympPValLaw Q Q_XYC V) := by
  classical
  refine ⟨fun t ↦ nonpos_iff_eq_zero.mp ?_⟩
  set ν_Y := Q.map (Function.uncurry V)
  have hν_Y : IsProbabilityMeasure ν_Y :=
    (Measure.isProbabilityMeasure_map_iff hV.aemeasurable).mpr inferInstance
  set S : Set ℝ := {v : ℝ | ν_Y {v} = 0 ∧ ν_Y.real (Iio v) = t}
  refine (asympPValLaw_singleton_le_measure_plateau Q Q_XYC hV t).trans (hac ?_).le
  change ν_Y S = 0
  by_cases hS : S.Nonempty
  · obtain ⟨x₀, hx₀⟩ := hS
    have hcdf_eq (v : ℝ) (hv : v ∈ S) : cdf ν_Y v = t := by
      rw [cdf_eq_real, ← Iio_union_right, measureReal_union
        (Set.disjoint_iff.mpr fun _ ⟨ha, hb⟩ ↦ ha.ne hb) (measurableSet_singleton v)]
      have h0 : ν_Y.real {v} = 0 := (measureReal_eq_zero_iff (measure_ne_top ν_Y {v})).mpr hv.1
      linarith [hv.2]
    let M_min : Set ℝ := {w ∈ S | ∀ v ∈ S, w ≤ v}
    let Q_rat : Set ℚ := {q : ℚ | ∃ v ∈ S, v < (q : ℝ) ∧ (q : ℝ) < x₀}
    have h_sub : S ⊆ {z : ℝ | x₀ < z ∧ cdf ν_Y x₀ = cdf ν_Y z} ∪ {x₀} ∪ M_min ∪
        ⋃ q : ℚ, if q ∈ Q_rat then Ico (q : ℝ) x₀ else ∅ := by
      intro w hw
      rcases lt_trichotomy x₀ w with hgt | rfl | hlt
      · exact Or.inl (Or.inl (Or.inl ⟨hgt, (hcdf_eq x₀ hx₀).trans (hcdf_eq w hw).symm⟩))
      · exact Or.inl (Or.inl (Or.inr rfl))
      · by_cases hmin : ∀ v ∈ S, w ≤ v
        · exact Or.inl (Or.inr ⟨hw, hmin⟩)
        · push Not at hmin
          obtain ⟨v, hvS, hvw⟩ := hmin
          obtain ⟨q, hqv, hqw⟩ := exists_rat_btwn hvw
          refine Or.inr (mem_iUnion.mpr ⟨q, ?_⟩)
          have hq_mem : q ∈ Q_rat := ⟨v, hvS, hqv, hqw.trans hlt⟩
          rw [ite_eq_left_iff.mpr fun h ↦ absurd hq_mem h]
          exact ⟨hqw.le, hlt⟩
    have hM_null : ν_Y M_min = 0 := by
      by_cases hM : M_min.Nonempty
      · obtain ⟨w₀, hw₀S, hw₀_min⟩ := hM
        have h_eq : M_min = {w₀} := Set.ext fun w ↦
          ⟨fun ⟨hwS, hw_min⟩ ↦ mem_singleton_iff.mpr (le_antisymm (hw_min w₀ hw₀S) (hw₀_min w hwS)),
            fun hw ↦ hw.symm ▸ ⟨hw₀S, hw₀_min⟩⟩
        rw [h_eq]; exact hw₀S.1
      · rw [Set.not_nonempty_iff_eq_empty.mp hM, measure_empty]
    have hQ_null : ν_Y (⋃ q : ℚ, if q ∈ Q_rat then Ico (q : ℝ) x₀ else ∅) = 0 := by
      refine measure_iUnion_null fun q ↦ ?_
      split_ifs with hq
      · obtain ⟨v, hvS, hqv, hqx⟩ := hq
        have h_sub_Ico : Ico (q : ℝ) x₀ ⊆ Iio x₀ \ Iic v :=
          fun z hz ↦ ⟨hz.2, not_le.mpr (lt_of_lt_of_le hqv hz.1)⟩
        refine measure_mono_null h_sub_Ico ?_
        rw [← measureReal_eq_zero_iff (measure_ne_top ν_Y _),
          measureReal_sdiff (Iic_subset_Iio.mpr (hqv.trans hqx))
            measurableSet_Iic (measure_ne_top ν_Y _)]
        simp [← cdf_eq_real, hcdf_eq v hvS, hx₀.2]
      · exact measure_empty
    refine measure_mono_null h_sub ?_
    exact measure_union_null
      (measure_union_null (measure_union_null Measure.measure_plateau_eq_zero hx₀.1) hM_null)
      hQ_null
  · rw [Set.not_nonempty_iff_eq_empty.mp hS, measure_empty]

/-- Sufficient condition for `NullSingletonClass (asympPValLaw Q Q_XYC V)` when `Q.map V` has full
support on `ℝ` and every score atom of `Q_XYC` is also an atom of `Q`. -/
theorem nullSingletonClass_asympPValLaw_of_atoms
    (Q : Measure (𝒳 × 𝒴)) [IsProbabilityMeasure Q]
    (Q_XYC : Measure ((𝒳 × 𝒴) × 𝒴)) [IsProbabilityMeasure Q_XYC]
    {V : 𝒳 → 𝒴 → ℝ} (hV : Measurable (Function.uncurry V))
    (hsupp : (Q.map (Function.uncurry V)).support = Set.univ)
    (hatoms : ∀ v : ℝ, Q_XYC {p | V p.1.1 p.2 = v} ≠ 0 → Q {z | V z.1 z.2 = v} ≠ 0) :
    NullSingletonClass (asympPValLaw Q Q_XYC V) := by
  refine ⟨fun t ↦ nonpos_iff_eq_zero.mp ?_⟩
  set ν_Y := Q.map (Function.uncurry V)
  have hν_Y : IsProbabilityMeasure ν_Y :=
    (Measure.isProbabilityMeasure_map_iff hV.aemeasurable).mpr inferInstance
  have hV_C : Measurable fun p : (𝒳 × 𝒴) × 𝒴 ↦ V p.1.1 p.2 :=
    hV.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  set ν_C := Q_XYC.map (fun p ↦ V p.1.1 p.2)
  set S : Set ℝ := {v : ℝ | ν_Y {v} = 0 ∧ ν_Y.real (Iio v) = t}
  refine (asympPValLaw_singleton_le_measure_plateau Q Q_XYC hV t).trans ?_
  change ν_C S ≤ 0
  by_cases hS : S.Nonempty
  · obtain ⟨v₀, hv₀⟩ := hS
    have hstrict : StrictMonoOn (cdf ν_Y) Set.univ :=
      Measure.strictMonoOn_cdf_of_subset_support ν_Y ordConnected_univ hsupp.symm.subset
    have hcdf_eq (v : ℝ) (hv : v ∈ S) : cdf ν_Y v = t := by
      rw [cdf_eq_real, ← Iio_union_right, measureReal_union
        (Set.disjoint_iff.mpr fun _ ⟨ha, hb⟩ ↦ ha.ne hb) (measurableSet_singleton v)]
      have h0 : ν_Y.real {v} = 0 := (measureReal_eq_zero_iff (measure_ne_top ν_Y {v})).mpr hv.1
      linarith [hv.2]
    have hS_sub : S ⊆ {v₀} := fun v hv ↦ mem_singleton_iff.mpr <| by
      rcases lt_trichotomy v v₀ with hlt | rfl | hgt
      · exact absurd ((hcdf_eq v hv).trans (hcdf_eq v₀ hv₀).symm)
          (hstrict (mem_univ v) (mem_univ v₀) hlt).ne
      · rfl
      · exact absurd ((hcdf_eq v₀ hv₀).trans (hcdf_eq v hv).symm)
          (hstrict (mem_univ v₀) (mem_univ v) hgt).ne
    refine (measure_mono hS_sub).trans ?_
    rw [Measure.map_apply hV_C (measurableSet_singleton v₀)]
    have hQ0 : Q {z | V z.1 z.2 = v₀} = 0 := by
      have hm := hv₀.1
      rwa [Measure.map_apply hV (measurableSet_singleton v₀)] at hm
    have hQC0 : Q_XYC {p | V p.1.1 p.2 = v₀} = 0 := by
      by_contra hne
      exact hatoms v₀ hne hQ0
    exact hQC0.le
  · rw [Set.not_nonempty_iff_eq_empty.mp hS, measure_empty]

/-- **Appendix B.4 Lemma B.2 (`\label{lem:tau_conv}`, `appendix.tex:694-703`)**: uniform almost-sure
convergence of the empirical CDF of the randomized weighted conformal p-values on `[0, 1]` to
`asympPValCDF Q Q_XYC V` as `(m, n) → (∞, ∞)` when `asympPValLaw Q Q_XYC V` has no atoms. -/
theorem tendsto_sSup_bhEmpiricalCDF_ae {μ : Measure Ω} [IsProbabilityMeasure μ]
    {P Q : Measure (𝒳 × 𝒴)} {w : 𝒳 → ℝ} (h : IsCovariateShift P Q w)
    {M : ℝ} (hM : 0 < M) (hwM : ∀ x, w x ≤ M)
    {V : 𝒳 → 𝒴 → ℝ} (hV : Measurable (Function.uncurry V))
    {Q_XYC : Measure ((𝒳 × 𝒴) × 𝒴)} [IsProbabilityMeasure Q_XYC]
    [NullSingletonClass (asympPValLaw Q Q_XYC V)]
    {Z_cal : ℕ → Ω → 𝒳 × 𝒴} (hZ_cal : ∀ i, Measurable (Z_cal i))
    (hmap_cal : ∀ i, μ.map (Z_cal i) = P)
    (hindep_cal : Pairwise fun i j ↦ IndepFun (Z_cal i) (Z_cal j) μ)
    {Z_testC : ℕ → Ω → (𝒳 × 𝒴) × 𝒴} {U : ℕ → Ω → ℝ}
    (hZ_testC : ∀ j, Measurable (Z_testC j)) (hU : ∀ j, Measurable (U j))
    (hmap_test : ∀ j, μ.map (fun ω ↦ (Z_testC j ω, U j ω)) = Q_XYC.prod unitIntervalMeasure)
    (hindep_test : Pairwise fun j l ↦
      IndepFun (fun ω ↦ (Z_testC j ω, U j ω)) (fun ω ↦ (Z_testC l ω, U l ω)) μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun mn : ℕ × ℕ ↦ sSup ((Set.Icc (0 : ℝ) 1).image fun t ↦
        |((mn.1 + 1 : ℕ) : ℝ)⁻¹ * (∑ j : Fin (mn.1 + 1),
          if randWeightedConformalPVal w V (fun i : Fin (mn.2 + 1) ↦ Z_cal i ω)
              (Z_testC j ω).1.1 (Z_testC j ω).2 (U j ω) ≤ t then (1 : ℝ) else 0) -
          asympPValCDF Q Q_XYC V t|)) (atTop ×ˢ atTop) (𝓝 0) := by
  have hQ_prob := h.isProbabilityMeasure_right
  set ν := asympPValLaw Q Q_XYC V
  have hν_prob : IsProbabilityMeasure ν := isProbabilityMeasure_asympPValLaw Q Q_XYC hV
  have hφ_meas : Measurable fun p : ((𝒳 × 𝒴) × 𝒴) × ℝ ↦
      limitWeightedPValCDF Q V (V p.1.1.1 p.1.2) p.2 := measurable_asympPValFun Q hV
  let X_inf : ℕ → Ω → ℝ := fun j ω ↦
    limitWeightedPValCDF Q V (V (Z_testC j ω).1.1 (Z_testC j ω).2) (U j ω)
  have hX_meas (j : ℕ) : Measurable (X_inf j) := hφ_meas.comp ((hZ_testC j).prodMk (hU j))
  have hX_map (j : ℕ) : μ.map (X_inf j) = ν := by
    rw [show X_inf j = (fun p : ((𝒳 × 𝒴) × 𝒴) × ℝ ↦
        limitWeightedPValCDF Q V (V p.1.1.1 p.1.2) p.2) ∘ fun ω ↦ (Z_testC j ω, U j ω) from rfl,
      ← Measure.map_map hφ_meas ((hZ_testC j).prodMk (hU j)), hmap_test j, ← asympPValLaw_def]
  have hX_indep : Pairwise fun j l ↦ IndepFun (X_inf j) (X_inf l) μ :=
    fun _ _ hjl ↦ (hindep_test hjl).comp hφ_meas hφ_meas
  have hU_mem : ∀ᵐ ω ∂μ, ∀ j : ℕ, U j ω ∈ Set.Icc (0 : ℝ) 1 := by
    rw [ae_all_iff]
    intro j
    have hmap_u : μ.map (U j) = unitIntervalMeasure := by
      have h1 : U j = Prod.snd ∘ fun ω ↦ (Z_testC j ω, U j ω) := rfl
      rw [h1, ← Measure.map_map measurable_snd ((hZ_testC j).prodMk (hU j)), hmap_test j,
        Measure.map_snd_prod, measure_univ, one_smul]
    have hae_u : ∀ᵐ u ∂unitIntervalMeasure, u ∈ Set.Icc (0 : ℝ) 1 := by
      rw [unitIntervalMeasure_def]
      exact ae_restrict_mem measurableSet_Icc
    exact ae_of_ae_map (hU j).aemeasurable (hmap_u.symm ▸ hae_u)
  have h_uc : UniformContinuousOn (cdf ν) (Set.Icc (-1 : ℝ) 2) :=
    isCompact_Icc.uniformContinuousOn_of_continuous
      (Measure.continuous_cdf_of_noAtoms ν).continuousOn
  filter_upwards [hU_mem, tendsto_sSup_randWeightedPValFromScores_ae h hZ_cal hmap_cal hindep_cal
    hV hM, tendsto_sSup_abs_empiricalCdf_sub_cdf_ae hX_meas hX_map hX_indep]
    with ω hω_u hω_cal hω_ks
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨η, hη_pos, hη_uc⟩ := Metric.uniformContinuousOn_iff.mp h_uc (ε / 3) (by positivity)
  set η₀ := min (η / 2) 1
  have hη₀_pos : 0 < η₀ := lt_min (half_pos hη_pos) zero_lt_one
  have hev_n := hω_cal.eventually (Metric.ball_mem_nhds 0 hη₀_pos)
  have hev_m := hω_ks.eventually (Metric.ball_mem_nhds 0 (by positivity : 0 < ε / 3))
  rw [Filter.eventually_prod_iff]
  refine ⟨_, hev_m, _, hev_n, fun {m} hm {n} hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero] at hm hn ⊢
  set δ := sSup {d : ℝ | ∃ v : ℝ, ∃ u ∈ Set.Icc (0 : ℝ) 1, ∃ w₀ ∈ Set.Icc (0 : ℝ) M,
    d = |randWeightedPValFromScores (fun i : Fin (n + 1) ↦ w (Z_cal i ω).1)
      (fun i : Fin (n + 1) ↦ V (Z_cal i ω).1 (Z_cal i ω).2) w₀ v u -
      limitWeightedPValCDF Q V v u|}
  have hδ_bdd : BddAbove {d : ℝ | ∃ v : ℝ, ∃ u ∈ Set.Icc (0 : ℝ) 1, ∃ w₀ ∈ Set.Icc (0 : ℝ) M,
      d = |randWeightedPValFromScores (fun i : Fin (n + 1) ↦ w (Z_cal i ω).1)
        (fun i : Fin (n + 1) ↦ V (Z_cal i ω).1 (Z_cal i ω).2) w₀ v u -
        limitWeightedPValCDF Q V v u|} := by
    refine ⟨2, ?_⟩
    rintro _ ⟨v, u, hu, w₀, hw₀, rfl⟩
    refine abs_le.mpr ⟨?_, ?_⟩
    · linarith [randWeightedPValFromScores_nonneg (fun i ↦ h.weight_nonneg (Z_cal i ω).1)
        (fun i : Fin (n + 1) ↦ V (Z_cal i ω).1 (Z_cal i ω).2) hw₀.1 v hu.1,
        limitWeightedPValCDF_le_one Q V hV v hu.2]
    · linarith [randWeightedPValFromScores_le_one (fun i ↦ h.weight_nonneg (Z_cal i ω).1)
        (fun i : Fin (n + 1) ↦ V (Z_cal i ω).1 (Z_cal i ω).2) hw₀.1 v hu.2,
        limitWeightedPValCDF_nonneg Q V v hu.1]
  have hδ_nonneg : 0 ≤ δ :=
    (abs_nonneg _).trans (le_csSup hδ_bdd ⟨0, 0, ⟨le_rfl, zero_le_one⟩, 0, ⟨le_rfl, hM.le⟩, rfl⟩)
  have hδ_lt : δ < η₀ := by rwa [abs_of_nonneg hδ_nonneg] at hn
  set ks := sSup (Set.range fun s : ℝ ↦ |empiricalCdf (fun j ↦ X_inf j ω) m s - cdf ν s|)
  have hks_bdd : BddAbove (Set.range fun s : ℝ ↦
      |empiricalCdf (fun j ↦ X_inf j ω) m s - cdf ν s|) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨s, rfl⟩
    rw [empiricalCdf_eq_empiricalCdfOfFintype]
    refine abs_le.mpr ⟨?_, ?_⟩
    · linarith [empiricalCdfOfFintype_nonneg (fun j : Fin (m + 1) ↦ X_inf j ω) s,
        cdf_le_one ν s]
    · linarith [empiricalCdfOfFintype_le_one (fun j : Fin (m + 1) ↦ X_inf j ω) s,
        cdf_nonneg ν s]
  have hks_nonneg : 0 ≤ ks := (abs_nonneg _).trans (le_csSup hks_bdd ⟨0, rfl⟩)
  have hks_lt : ks < ε / 3 := by rwa [abs_of_nonneg hks_nonneg] at hm
  have h_img_bdd : BddAbove ((Set.Icc (0 : ℝ) 1).image fun t ↦
      |((m + 1 : ℕ) : ℝ)⁻¹ * (∑ j : Fin (m + 1),
        if randWeightedConformalPVal w V (fun i : Fin (n + 1) ↦ Z_cal i ω)
            (Z_testC j ω).1.1 (Z_testC j ω).2 (U j ω) ≤ t then (1 : ℝ) else 0) -
        asympPValCDF Q Q_XYC V t|) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨t, _, rfl⟩
    have h0 : 0 ≤ ((m + 1 : ℕ) : ℝ)⁻¹ * ∑ j : Fin (m + 1),
        if randWeightedConformalPVal w V (fun i : Fin (n + 1) ↦ Z_cal i ω)
            (Z_testC j ω).1.1 (Z_testC j ω).2 (U j ω) ≤ t then (1 : ℝ) else 0 :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num)
    have h1 : ((m + 1 : ℕ) : ℝ)⁻¹ * (∑ j : Fin (m + 1),
        if randWeightedConformalPVal w V (fun i : Fin (n + 1) ↦ Z_cal i ω)
            (Z_testC j ω).1.1 (Z_testC j ω).2 (U j ω) ≤ t then (1 : ℝ) else 0) ≤ 1 := by
      have hle_sum : (∑ j : Fin (m + 1),
          if randWeightedConformalPVal w V (fun i : Fin (n + 1) ↦ Z_cal i ω)
              (Z_testC j ω).1.1 (Z_testC j ω).2 (U j ω) ≤ t then (1 : ℝ) else 0) ≤
          ∑ _ : Fin (m + 1), (1 : ℝ) :=
        Finset.sum_le_sum fun _ _ ↦ by split_ifs <;> norm_num
      refine (mul_le_mul_of_nonneg_left hle_sum (by positivity)).trans_eq ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
        inv_mul_cancel₀ (by positivity)]
    exact abs_le.mpr ⟨by linarith [asympPValCDF_le_one Q Q_XYC V t],
      by linarith [asympPValCDF_nonneg Q Q_XYC V t]⟩
  have h_sup_nonneg : 0 ≤ sSup ((Set.Icc (0 : ℝ) 1).image fun t ↦
      |((m + 1 : ℕ) : ℝ)⁻¹ * (∑ j : Fin (m + 1),
        if randWeightedConformalPVal w V (fun i : Fin (n + 1) ↦ Z_cal i ω)
            (Z_testC j ω).1.1 (Z_testC j ω).2 (U j ω) ≤ t then (1 : ℝ) else 0) -
        asympPValCDF Q Q_XYC V t|) :=
    (abs_nonneg _).trans (le_csSup h_img_bdd ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩)
  rw [abs_of_nonneg h_sup_nonneg]
  refine lt_of_le_of_lt (csSup_le ⟨_, ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩⟩ ?_)
    (show 2 * ε / 3 < ε by linarith)
  rintro _ ⟨t, ht, rfl⟩
  dsimp only
  rw [asympPValCDF_eq_cdf Q Q_XYC hV t]
  have hp_diff (j : Fin (m + 1)) :
      |randWeightedConformalPVal w V (fun i : Fin (n + 1) ↦ Z_cal i ω)
          (Z_testC j ω).1.1 (Z_testC j ω).2 (U j ω) - X_inf j ω| ≤ δ := by
    rw [randWeightedConformalPVal_def]
    exact le_csSup hδ_bdd ⟨V (Z_testC j ω).1.1 (Z_testC j ω).2, U j ω, hω_u j,
      w (Z_testC j ω).1.1, ⟨h.weight_nonneg _, hwM _⟩, rfl⟩
  have hemp_eq (s : ℝ) : empiricalCdf (fun j ↦ X_inf j ω) m s =
      ((m + 1 : ℕ) : ℝ)⁻¹ * ∑ j : Fin (m + 1), if X_inf j ω ≤ s then (1 : ℝ) else 0 := by
    rw [empiricalCdf_eq_empiricalCdfOfFintype, empiricalCdfOfFintype_apply, Fintype.card_fin]
    refine congrArg _ (Finset.sum_congr rfl fun j _ ↦ ?_)
    simp [Set.indicator_apply]
  have h_upper : ((m + 1 : ℕ) : ℝ)⁻¹ * (∑ j : Fin (m + 1),
        if randWeightedConformalPVal w V (fun i : Fin (n + 1) ↦ Z_cal i ω)
            (Z_testC j ω).1.1 (Z_testC j ω).2 (U j ω) ≤ t then (1 : ℝ) else 0) ≤
      cdf ν (t + δ) + ks := by
    have hsum_le : ((m + 1 : ℕ) : ℝ)⁻¹ * (∑ j : Fin (m + 1),
          if randWeightedConformalPVal w V (fun i : Fin (n + 1) ↦ Z_cal i ω)
              (Z_testC j ω).1.1 (Z_testC j ω).2 (U j ω) ≤ t then (1 : ℝ) else 0) ≤
        empiricalCdf (fun j ↦ X_inf j ω) m (t + δ) := by
      rw [hemp_eq (t + δ)]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) (by positivity)
      split_ifs with h1 h2
      · exact le_rfl
      · exfalso; exact h2 (by linarith [(abs_le.mp (hp_diff j)).1])
      · norm_num
      · exact le_rfl
    have hks_le : empiricalCdf (fun j ↦ X_inf j ω) m (t + δ) - cdf ν (t + δ) ≤ ks :=
      (le_abs_self _).trans (le_csSup hks_bdd ⟨t + δ, rfl⟩)
    linarith
  have h_lower : cdf ν (t - δ) - ks ≤ ((m + 1 : ℕ) : ℝ)⁻¹ * (∑ j : Fin (m + 1),
        if randWeightedConformalPVal w V (fun i : Fin (n + 1) ↦ Z_cal i ω)
            (Z_testC j ω).1.1 (Z_testC j ω).2 (U j ω) ≤ t then (1 : ℝ) else 0) := by
    have hsum_ge : empiricalCdf (fun j ↦ X_inf j ω) m (t - δ) ≤
        ((m + 1 : ℕ) : ℝ)⁻¹ * (∑ j : Fin (m + 1),
          if randWeightedConformalPVal w V (fun i : Fin (n + 1) ↦ Z_cal i ω)
              (Z_testC j ω).1.1 (Z_testC j ω).2 (U j ω) ≤ t then (1 : ℝ) else 0) := by
      rw [hemp_eq (t - δ)]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) (by positivity)
      split_ifs with h1 h2
      · exact le_rfl
      · exfalso; exact h2 (by linarith [(abs_le.mp (hp_diff j)).2])
      · norm_num
      · exact le_rfl
    have hks_ge : cdf ν (t - δ) - empiricalCdf (fun j ↦ X_inf j ω) m (t - δ) ≤ ks := by
      rw [← neg_sub]; exact (neg_le_abs _).trans (le_csSup hks_bdd ⟨t - δ, rfl⟩)
    linarith
  have hδ_le1 : δ ≤ 1 := hδ_lt.le.trans (min_le_right _ _)
  have hδ_lt_η : δ < η := hδ_lt.trans_le ((min_le_left _ _).trans (by linarith))
  have h_uc_add : |cdf ν (t + δ) - cdf ν t| < ε / 3 := by
    simpa [Real.dist_eq] using hη_uc (t + δ) ⟨by linarith [ht.1], by linarith [ht.2]⟩
      t ⟨by linarith [ht.1], by linarith [ht.2]⟩
      (by simp [abs_of_nonneg hδ_nonneg, hδ_lt_η])
  have h_uc_sub : |cdf ν (t - δ) - cdf ν t| < ε / 3 := by
    simpa [Real.dist_eq] using hη_uc (t - δ) ⟨by linarith [ht.1], by linarith [ht.2]⟩
      t ⟨by linarith [ht.1], by linarith [ht.2]⟩ (by
        rw [Real.dist_eq, show t - δ - t = -δ by ring, abs_neg, abs_of_nonneg hδ_nonneg]
        exact hδ_lt_η)
  rw [abs_le]
  exact ⟨by linarith [(abs_lt.mp h_uc_sub).1], by linarith [(abs_lt.mp h_uc_add).2]⟩

end AsympPValLawAndLemmaB2

/-! ### Section 3: Atom counterexample for Lemma B.2 -/

section TauConvAtomCounterexample

private lemma isProbabilityMeasure_halfBool :
    IsProbabilityMeasure
      ((1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false) := by
  constructor
  simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, measure_univ, mul_one]
  exact ENNReal.add_halves 1

private lemma unitIntervalMeasure_map_one_sub :
    unitIntervalMeasure.map (fun y : ℝ ↦ 1 - y) = unitIntervalMeasure := by
  have hr_meas : Measurable fun y : ℝ ↦ 1 - y := measurable_const.sub measurable_id
  have hvol_map : (volume : Measure ℝ).map (fun y : ℝ ↦ 1 - y) = volume := by
    have hcomp : (fun y : ℝ ↦ 1 - y) = (fun y : ℝ ↦ 1 + y) ∘ Neg.neg := by
      ext y; dsimp; ring
    rw [hcomp, ← Measure.map_map (measurable_const_add 1) measurable_neg,
      Measure.map_neg_eq_self volume, (measurePreserving_add_left volume (1 : ℝ)).map_eq]
  ext s hs
  rw [Measure.map_apply hr_meas hs, unitIntervalMeasure_def,
    Measure.restrict_apply (hr_meas hs), Measure.restrict_apply hs]
  have hset : (fun y : ℝ ↦ 1 - y) ⁻¹' s ∩ Icc 0 1 = (fun y : ℝ ↦ 1 - y) ⁻¹' (s ∩ Icc 0 1) := by
    ext y
    simp only [mem_inter_iff, mem_preimage, mem_Icc]
    exact ⟨fun ⟨hy, h0, h1⟩ ↦ ⟨hy, by linarith, by linarith⟩,
      fun ⟨hy, h0, h1⟩ ↦ ⟨hy, by linarith, by linarith⟩⟩
  rw [hset, ← Measure.map_apply hr_meas (hs.inter measurableSet_Icc), hvol_map]

private lemma covariateShift_bool_prod_snd {ν_y : Measure ℝ} [IsProbabilityMeasure ν_y] :
    let μ_b : Measure Bool :=
      (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false
    let P : Measure (Bool × ℝ) := μ_b.prod ν_y
    let w : Bool → ℝ := fun b ↦ if b then 3 / 2 else 1 / 2
    let Q : Measure (Bool × ℝ) := P.withDensity fun z ↦ ENNReal.ofReal (w z.1)
    IsCovariateShift P Q w ∧ P ≠ Q ∧ Q.map Prod.snd = ν_y := by
  intro μ_b P w Q
  have hμb : IsProbabilityMeasure μ_b := isProbabilityMeasure_halfBool
  have hw_meas : Measurable w := Measurable.of_discrete
  have hw_pos : ∀ b, 0 < w b := fun b ↦ by cases b <;> norm_num [w]
  have h_int_w : ∫⁻ b, ENNReal.ofReal (w b) ∂μ_b = 1 := by
    simp only [μ_b, lintegral_add_measure, lintegral_smul_measure, lintegral_dirac,
      smul_eq_mul, w, ite_true, Bool.false_eq_true, ite_false]
    have h12 : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
    rw [h12, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  have hQ_snd : Q.map Prod.snd = ν_y := by
    ext s hs
    rw [Measure.map_apply measurable_snd hs]
    dsimp only [Q, P]
    rw [withDensity_apply _ (measurable_snd hs), ← lintegral_indicator (measurable_snd hs)]
    have h_ind : (Prod.snd ⁻¹' s).indicator (fun z : Bool × ℝ ↦ ENNReal.ofReal (w z.1)) =
        fun z : Bool × ℝ ↦ ENNReal.ofReal (w z.1) * s.indicator (fun _ ↦ (1 : ℝ≥0∞)) z.2 := by
      ext ⟨b, y⟩; by_cases hy : y ∈ s <;> simp [hy]
    rw [h_ind]
    dsimp only
    rw [lintegral_prod_mul hw_meas.ennreal_ofReal.aemeasurable
      (measurable_const.indicator hs).aemeasurable, h_int_w, one_mul,
      lintegral_indicator hs, lintegral_const, Measure.restrict_apply_univ, one_mul]
  have hQ_prob : IsProbabilityMeasure Q := by
    constructor
    have hu := congrArg (fun m : Measure ℝ ↦ m univ) hQ_snd
    rw [Measure.map_apply measurable_snd .univ, preimage_univ, measure_univ (μ := ν_y)] at hu
    exact hu
  have h_cov : IsCovariateShift P Q w := ⟨inferInstance, hQ_prob, hw_meas, hw_pos, rfl⟩
  have hP_ne_Q : P ≠ Q := by
    intro heq
    have h1 := congrArg (fun m : Measure (Bool × ℝ) ↦ m ({true} ×ˢ univ)) heq
    have hp : P ({true} ×ˢ univ) = 1 / 2 := by
      dsimp only [P]
      rw [Measure.prod_prod, measure_univ, mul_one]
      simp [μ_b]
    have hq : Q ({true} ×ˢ univ) = 3 / 4 := by
      dsimp only [Q, P]
      rw [withDensity_apply _ ((measurableSet_singleton true).prod .univ),
        ← lintegral_indicator ((measurableSet_singleton true).prod .univ)]
      have h_ind : (({true} : Set Bool) ×ˢ (univ : Set ℝ)).indicator
            (fun z : Bool × ℝ ↦ ENNReal.ofReal (w z.1)) =
          fun z : Bool × ℝ ↦ ({true} : Set Bool).indicator (fun b ↦ ENNReal.ofReal (w b)) z.1 *
            (fun _ : ℝ ↦ (1 : ℝ≥0∞)) z.2 := by
        ext ⟨b, y⟩; cases b <;> simp
      rw [h_ind]
      dsimp only
      rw [lintegral_prod_mul (hw_meas.ennreal_ofReal.indicator
        (measurableSet_singleton true)).aemeasurable measurable_const.aemeasurable,
        lintegral_const, measure_univ, mul_one]
      simp only [μ_b, lintegral_add_measure, lintegral_smul_measure, lintegral_dirac,
        smul_eq_mul, mem_singleton_iff, indicator_of_mem, Bool.false_eq_true, not_false_eq_true,
        indicator_of_notMem, mul_zero, add_zero, w, ite_true]
      have h12 : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by
        rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
      have h34 : (3 / 4 : ℝ≥0∞) = ENNReal.ofReal (3 / 4) := by
        rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_ofNat, ENNReal.ofReal_ofNat]
      rw [h12, h34, ← ENNReal.ofReal_mul (by norm_num)]; norm_num
    rw [hp, hq] at h1
    have h_diff := congrArg ENNReal.toReal h1
    norm_num [ENNReal.toReal_div] at h_diff
  exact ⟨h_cov, hP_ne_Q, hQ_snd⟩

private lemma infinitePi_prod_laws {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (ν₁ : Measure α) [IsProbabilityMeasure ν₁] (ν₂ : Measure β) [IsProbabilityMeasure ν₂] :
    let μ₁ := Measure.infinitePi fun _ : ℕ ↦ ν₁
    let μ₂ := Measure.infinitePi fun _ : ℕ ↦ ν₂
    let μ := μ₁.prod μ₂
    (∀ i : ℕ, μ.map (fun ω : (ℕ → α) × (ℕ → β) ↦ ω.1 i) = ν₁) ∧
      iIndepFun (fun i (ω : (ℕ → α) × (ℕ → β)) ↦ ω.1 i) μ ∧
      (∀ j : ℕ, μ.map (fun ω : (ℕ → α) × (ℕ → β) ↦ ω.2 j) = ν₂) ∧
      iIndepFun (fun j (ω : (ℕ → α) × (ℕ → β)) ↦ ω.2 j) μ ∧
      IndepFun (fun ω : (ℕ → α) × (ℕ → β) ↦ ω.1) (fun ω ↦ ω.2) μ := by
  intro μ₁ μ₂ μ
  have h1_law (i : ℕ) : μ.map (fun ω : (ℕ → α) × (ℕ → β) ↦ ω.1 i) = ν₁ := by
    have hc : (fun ω : (ℕ → α) × (ℕ → β) ↦ ω.1 i) = (fun z : ℕ → α ↦ z i) ∘ Prod.fst := rfl
    rw [hc, ← Measure.map_map (measurable_pi_apply i) measurable_fst, Measure.map_fst_prod,
      measure_univ, one_smul, Measure.infinitePi_map_eval]
  have h1_ind : iIndepFun (fun i (ω : (ℕ → α) × (ℕ → β)) ↦ ω.1 i) μ := by
    have hi : iIndepFun (fun i (z : ℕ → α) ↦ z i) μ₁ :=
      iIndepFun_infinitePi (P := fun _ : ℕ ↦ ν₁) (fun _ ↦ measurable_id)
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at hi ⊢
    intro S sets hsets
    have hpre (i : ℕ) : (fun ω : (ℕ → α) × (ℕ → β) ↦ ω.1 i) ⁻¹' sets i =
        ((fun z : ℕ → α ↦ z i) ⁻¹' sets i) ×ˢ univ := by ext ⟨_, _⟩; simp
    have hinter : (⋂ i ∈ S, (fun ω : (ℕ → α) × (ℕ → β) ↦ ω.1 i) ⁻¹' sets i) =
        (⋂ i ∈ S, (fun z : ℕ → α ↦ z i) ⁻¹' sets i) ×ˢ univ := by ext ⟨_, _⟩; simp
    rw [hinter, Measure.prod_prod, measure_univ, mul_one, hi S hsets]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [hpre i, Measure.prod_prod, measure_univ, mul_one]
  have h2_law (j : ℕ) : μ.map (fun ω : (ℕ → α) × (ℕ → β) ↦ ω.2 j) = ν₂ := by
    have hc : (fun ω : (ℕ → α) × (ℕ → β) ↦ ω.2 j) = (fun t : ℕ → β ↦ t j) ∘ Prod.snd := rfl
    rw [hc, ← Measure.map_map (measurable_pi_apply j) measurable_snd, Measure.map_snd_prod,
      measure_univ, one_smul, Measure.infinitePi_map_eval]
  have h2_ind : iIndepFun (fun j (ω : (ℕ → α) × (ℕ → β)) ↦ ω.2 j) μ := by
    have hi : iIndepFun (fun j (t : ℕ → β) ↦ t j) μ₂ :=
      iIndepFun_infinitePi (P := fun _ : ℕ ↦ ν₂) (fun _ ↦ measurable_id)
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at hi ⊢
    intro S sets hsets
    have hpre (j : ℕ) : (fun ω : (ℕ → α) × (ℕ → β) ↦ ω.2 j) ⁻¹' sets j =
        univ ×ˢ ((fun t : ℕ → β ↦ t j) ⁻¹' sets j) := by ext ⟨_, _⟩; simp
    have hinter : (⋂ j ∈ S, (fun ω : (ℕ → α) × (ℕ → β) ↦ ω.2 j) ⁻¹' sets j) =
        univ ×ˢ (⋂ j ∈ S, (fun t : ℕ → β ↦ t j) ⁻¹' sets j) := by ext ⟨_, _⟩; simp
    rw [hinter, Measure.prod_prod, measure_univ, one_mul, hi S hsets]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [hpre j, Measure.prod_prod, measure_univ, one_mul]
  have h12 : IndepFun (fun ω : (ℕ → α) × (ℕ → β) ↦ ω.1) (fun ω ↦ ω.2) μ := by
    rw [indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
      measurable_snd.aemeasurable]
    simp [μ, Measure.map_fst_prod, Measure.map_snd_prod]
  exact ⟨h1_law, h1_ind, h2_law, h2_ind, h12⟩

private lemma integral_finset_sum_fun {α ι : Type*} [MeasurableSpace α] (s : Finset ι)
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

private lemma tau_conv_contradiction
    {Q : Measure (Bool × ℝ)} {Q_XYC : Measure ((Bool × ℝ) × ℝ)} [IsProbabilityMeasure Q_XYC]
    {w : Bool → ℝ} (hw_meas : Measurable w) (hw_pos : ∀ b, 0 < w b)
    (h_cdf_half : asympPValCDF Q Q_XYC (fun _ y ↦ y) (1 / 2) = 1)
    (hae_q : ∀ᵐ x : (Bool × ℝ) × ℝ ∂Q_XYC, x.2 = 1 / 2)
    (μ_cal : Measure (ℕ → Bool × ℝ)) [IsProbabilityMeasure μ_cal]
    (hcal_snd : ∀ i : ℕ, (μ_cal.map fun z : ℕ → Bool × ℝ ↦ (z i).2) = unitIntervalMeasure)
    (hΦ_map : μ_cal.map (fun z i ↦ ((z i).1, 1 - (z i).2)) = μ_cal)
    (μ_test : Measure (ℕ → ((Bool × ℝ) × ℝ) × ℝ)) [IsProbabilityMeasure μ_test]
    (htest_fst : ∀ j : ℕ, (μ_test.map fun t : ℕ → ((Bool × ℝ) × ℝ) × ℝ ↦ (t j).1) = Q_XYC)
    (htest_snd : ∀ j : ℕ, (μ_test.map fun t : ℕ → ((Bool × ℝ) × ℝ) × ℝ ↦ (t j).2) =
      unitIntervalMeasure)
    (h_tendsto : ∀ᵐ ω : (ℕ → Bool × ℝ) × (ℕ → ((Bool × ℝ) × ℝ) × ℝ) ∂(μ_cal.prod μ_test),
      Tendsto (fun mn : ℕ × ℕ ↦ sSup ((Set.Icc (0 : ℝ) 1).image fun t ↦
        |((mn.1 + 1 : ℕ) : ℝ)⁻¹ * (∑ j : Fin (mn.1 + 1),
          if randWeightedConformalPVal w (fun _ y ↦ y) (fun i : Fin (mn.2 + 1) ↦ ω.1 i)
              (ω.2 j).1.1.1 (ω.2 j).1.2 (ω.2 j).2 ≤ t then (1 : ℝ) else 0) -
          asympPValCDF Q Q_XYC (fun _ y ↦ y) t|)) (atTop ×ˢ atTop) (𝓝 0)) :
    False := by
  let V : Bool → ℝ → ℝ := fun _ y ↦ y
  let Φ_cal : (ℕ → Bool × ℝ) → (ℕ → Bool × ℝ) := fun z i ↦ ((z i).1, 1 - (z i).2)
  have hΦ_meas : Measurable Φ_cal :=
    measurable_pi_iff.mpr fun i ↦
      (measurable_fst.prodMk (measurable_const.sub measurable_snd)).comp (measurable_pi_apply i)
  let A (k : ℕ) : Set (ℕ → Bool × ℝ) :=
    {z | (∑ i : Fin (k + 1), w (z i).1) / 2 ≤
      ∑ i : Fin (k + 1), if (z i).2 < 1 / 2 then w (z i).1 else 0}
  have hA_meas (k : ℕ) : MeasurableSet (A k) := by
    have hw_i (i : Fin (k + 1)) : Measurable fun z : ℕ → Bool × ℝ ↦ w (z i).1 :=
      hw_meas.comp (measurable_fst.comp (measurable_pi_apply (i : ℕ)))
    have hy_i (i : Fin (k + 1)) : Measurable fun z : ℕ → Bool × ℝ ↦ (z i).2 :=
      measurable_snd.comp (measurable_pi_apply (i : ℕ))
    exact measurableSet_le
      ((Finset.measurable_fun_sum _ fun i _ ↦ hw_i i).div_const 2)
      (Finset.measurable_fun_sum _ fun i _ ↦
        Measurable.ite (measurableSet_lt (hy_i i) measurable_const) (hw_i i) measurable_const)
  have hA_half (k : ℕ) : 1 / 2 ≤ μ_cal.real (A k) := by
    have hae_ne : ∀ᵐ z : ℕ → Bool × ℝ ∂μ_cal, ∀ i : Fin (k + 1), (z i).2 ≠ 1 / 2 := by
      rw [ae_all_iff]
      intro i
      have hae_u : ∀ᵐ y : ℝ ∂unitIntervalMeasure, y ≠ 1 / 2 := by
        rw [ae_iff, show {a : ℝ | ¬ a ≠ 1 / 2} = {1 / 2} by ext; simp, unitIntervalMeasure_def,
          Measure.restrict_apply (measurableSet_singleton _)]
        exact measure_mono_null inter_subset_left (measure_singleton _)
      exact ae_of_ae_map (measurable_snd.comp (measurable_pi_apply (i : ℕ))).aemeasurable
        ((hcal_snd i).symm ▸ hae_u)
    have hae_union : ∀ᵐ z : ℕ → Bool × ℝ ∂μ_cal, z ∈ A k ∪ Φ_cal ⁻¹' A k := by
      filter_upwards [hae_ne] with z hz
      have h_sum : (∑ i : Fin (k + 1), if (z i).2 < 1 / 2 then w (z i).1 else 0) +
          (∑ i : Fin (k + 1), if (Φ_cal z i).2 < 1 / 2 then w (Φ_cal z i).1 else 0) =
          ∑ i : Fin (k + 1), w (z i).1 := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        dsimp only [Φ_cal]
        by_cases hlt : (z i).2 < 1 / 2
        · have hnot : ¬ (1 - (z i).2 < 1 / 2) := by linarith
          rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt h,
            ite_eq_right_iff.mpr fun h ↦ absurd h hnot, add_zero]
        · have hgt : 1 / 2 < (z i).2 := lt_of_le_of_ne (not_lt.mp hlt) (hz i).symm
          have hyes : 1 - (z i).2 < 1 / 2 := by linarith
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hlt,
            ite_eq_left_iff.mpr fun h ↦ absurd hyes h, zero_add]
      have hW_eq : (∑ i : Fin (k + 1), w (Φ_cal z i).1) = ∑ i : Fin (k + 1), w (z i).1 := rfl
      by_cases hzA : z ∈ A k
      · exact Or.inl hzA
      · right
        simp only [A, mem_preimage, mem_ofPred_eq, hW_eq] at hzA ⊢
        linarith
    have h1_le : 1 ≤ μ_cal.real (A k ∪ Φ_cal ⁻¹' A k) := by
      have hm_univ : μ_cal univ ≤ μ_cal (A k ∪ Φ_cal ⁻¹' A k) :=
        measure_mono_ae (hae_union.mono fun _ hz _ ↦ hz)
      rw [measure_univ] at hm_univ
      have h_eq1 : μ_cal (A k ∪ Φ_cal ⁻¹' A k) = 1 := le_antisymm prob_le_one hm_univ
      simp [Measure.real, h_eq1]
    have h_pre : μ_cal.real (Φ_cal ⁻¹' A k) = μ_cal.real (A k) := by
      rw [← map_measureReal_apply hΦ_meas (hA_meas k), hΦ_map]
    linarith [measureReal_union_le (μ := μ_cal) (A k) (Φ_cal ⁻¹' A k)]
  let C_set (k : ℕ) : Set (ℕ → ((Bool × ℝ) × ℝ) × ℝ) :=
    {t | ∀ j : Fin (k + 1), (t j).1.2 = 1 / 2}
  have hC_meas (k : ℕ) : MeasurableSet (C_set k) := by
    have h_eq : C_set k = ⋂ j : Fin (k + 1), {t | (t j).1.2 = 1 / 2} := by ext t; simp [C_set]
    rw [h_eq]
    exact MeasurableSet.iInter fun j ↦ measurableSet_eq_fun
      (measurable_snd.comp (measurable_fst.comp (measurable_pi_apply (j : ℕ)))) measurable_const
  have hC_ae (k : ℕ) : ∀ᵐ t ∂μ_test, t ∈ C_set k := by
    simp only [C_set, mem_ofPred_eq]
    rw [ae_all_iff]
    intro j
    exact ae_of_ae_map (measurable_fst.comp (measurable_pi_apply (j : ℕ))).aemeasurable
      ((htest_fst j).symm ▸ hae_q)
  let g_test (k : ℕ) (t : ℕ → ((Bool × ℝ) × ℝ) × ℝ) : ℝ :=
    (C_set k).indicator (fun t ↦ ((k + 1 : ℕ) : ℝ)⁻¹ *
      ∑ j : Fin (k + 1), (Ioi (1 / 2 : ℝ)).indicator 1 (t j).2) t
  let g (k : ℕ) (ω : (ℕ → Bool × ℝ) × (ℕ → ((Bool × ℝ) × ℝ) × ℝ)) : ℝ :=
    (A k).indicator 1 ω.1 * g_test k ω.2
  have hg_meas (k : ℕ) : Measurable (g k) := by
    refine ((measurable_const.indicator (hA_meas k)).comp measurable_fst).mul ?_
    refine ((Measurable.const_mul ?_ _).indicator (hC_meas k)).comp measurable_snd
    exact Finset.measurable_fun_sum _ fun j _ ↦
      (measurable_const.indicator measurableSet_Ioi).comp
        (measurable_snd.comp (measurable_pi_apply (j : ℕ)))
  have hg_nonneg (k : ℕ) (ω) : 0 ≤ g k ω := by
    refine mul_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _) ?_
    refine Set.indicator_nonneg (fun _ _ ↦ mul_nonneg (by positivity)
      (Finset.sum_nonneg fun _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)) _
  have hg_le_one (k : ℕ) (ω) : g k ω ≤ 1 := by
    have h1 : (A k).indicator (1 : (ℕ → Bool × ℝ) → ℝ) ω.1 ≤ 1 := by
      by_cases h : ω.1 ∈ A k <;> simp [h]
    have h2 : g_test k ω.2 ≤ 1 := by
      by_cases h : ω.2 ∈ C_set k
      · simp only [g_test, h, indicator_of_mem]
        have hs : (∑ j : Fin (k + 1), (Ioi (1 / 2 : ℝ)).indicator (1 : ℝ → ℝ) (ω.2 j).2) ≤
            ∑ _ : Fin (k + 1), (1 : ℝ) :=
          Finset.sum_le_sum fun j _ ↦ by
            by_cases hj : (ω.2 j).2 ∈ Ioi (1 / 2 : ℝ)
            · rw [indicator_of_mem hj]; exact le_rfl
            · rw [indicator_of_notMem hj]; exact zero_le_one
        refine (mul_le_mul_of_nonneg_left hs (by positivity)).trans_eq ?_
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
          inv_mul_cancel₀ (by positivity)]
      · simp [g_test, h]
    exact (mul_le_mul h1 h2 (Set.indicator_nonneg (fun _ _ ↦ mul_nonneg (by positivity)
      (Finset.sum_nonneg fun _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)) _)
      zero_le_one).trans_eq (one_mul 1)
  have hg_le_sup (k : ℕ) (ω) :
      g k ω ≤ sSup ((Set.Icc (0 : ℝ) 1).image fun t ↦
        |((k + 1 : ℕ) : ℝ)⁻¹ * (∑ j : Fin (k + 1),
          if randWeightedConformalPVal w V (fun i : Fin (k + 1) ↦ ω.1 i)
              (ω.2 j).1.1.1 (ω.2 j).1.2 (ω.2 j).2 ≤ t then (1 : ℝ) else 0) -
          asympPValCDF Q Q_XYC V t|) := by
    have h_bdd : BddAbove ((Set.Icc (0 : ℝ) 1).image fun t ↦
        |((k + 1 : ℕ) : ℝ)⁻¹ * (∑ j : Fin (k + 1),
          if randWeightedConformalPVal w V (fun i : Fin (k + 1) ↦ ω.1 i)
              (ω.2 j).1.1.1 (ω.2 j).1.2 (ω.2 j).2 ≤ t then (1 : ℝ) else 0) -
          asympPValCDF Q Q_XYC V t|) := by
      refine ⟨2, ?_⟩
      rintro _ ⟨t, _, rfl⟩
      have h0 : 0 ≤ ((k + 1 : ℕ) : ℝ)⁻¹ * ∑ j : Fin (k + 1),
          if randWeightedConformalPVal w V (fun i : Fin (k + 1) ↦ ω.1 i)
              (ω.2 j).1.1.1 (ω.2 j).1.2 (ω.2 j).2 ≤ t then (1 : ℝ) else 0 :=
        mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num)
      have h1 : ((k + 1 : ℕ) : ℝ)⁻¹ * (∑ j : Fin (k + 1),
          if randWeightedConformalPVal w V (fun i : Fin (k + 1) ↦ ω.1 i)
              (ω.2 j).1.1.1 (ω.2 j).1.2 (ω.2 j).2 ≤ t then (1 : ℝ) else 0) ≤ 1 := by
        have hs : (∑ j : Fin (k + 1),
            if randWeightedConformalPVal w V (fun i : Fin (k + 1) ↦ ω.1 i)
                (ω.2 j).1.1.1 (ω.2 j).1.2 (ω.2 j).2 ≤ t then (1 : ℝ) else 0) ≤
            ∑ _ : Fin (k + 1), (1 : ℝ) :=
          Finset.sum_le_sum fun _ _ ↦ by split_ifs <;> norm_num
        refine (mul_le_mul_of_nonneg_left hs (by positivity)).trans_eq ?_
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
          inv_mul_cancel₀ (by positivity)]
      exact abs_le.mpr ⟨by linarith [asympPValCDF_le_one Q Q_XYC V t],
        by linarith [asympPValCDF_nonneg Q Q_XYC V t]⟩
    by_cases hA_mem : ω.1 ∈ A k
    · by_cases hC_mem : ω.2 ∈ C_set k
      · refine le_trans ?_ (le_csSup h_bdd ⟨1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩)
        dsimp only [g, g_test]
        rw [indicator_of_mem hA_mem, Pi.one_apply, one_mul, indicator_of_mem hC_mem, h_cdf_half]
        have h_pt (j : Fin (k + 1)) (huj : (ω.2 j).2 ∈ Ioi (1 / 2 : ℝ)) :
            ¬ (randWeightedConformalPVal w V (fun i : Fin (k + 1) ↦ ω.1 i)
              (ω.2 j).1.1.1 (ω.2 j).1.2 (ω.2 j).2 ≤ 1 / 2) := by
          rw [mem_Ioi] at huj
          rw [not_le, randWeightedConformalPVal_def, randWeightedPValFromScores_def]
          dsimp only [V]
          rw [hC_mem j]
          have hW_pos : 0 < ∑ i : Fin (k + 1), w (ω.1 i).1 :=
            Finset.sum_pos (fun i _ ↦ hw_pos _) Finset.univ_nonempty
          have hwj_pos : 0 < w (ω.2 j).1.1.1 := hw_pos _
          have hS_eq_nn : 0 ≤ ∑ i : Fin (k + 1),
              if (ω.1 i).2 = 1 / 2 then w (ω.1 i).1 else 0 :=
            Finset.sum_nonneg fun i _ ↦ by split_ifs; exacts [(hw_pos _).le, le_rfl]
          have h_Slt : (∑ i : Fin (k + 1), w (ω.1 i).1) / 2 ≤
              ∑ i : Fin (k + 1), if (ω.1 i).2 < 1 / 2 then w (ω.1 i).1 else 0 := hA_mem
          rw [div_lt_div_iff₀ (by positivity) (add_pos hW_pos hwj_pos)]
          nlinarith
        have h_sum_compl :
            (∑ j : Fin (k + 1), (Ioi (1 / 2 : ℝ)).indicator (1 : ℝ → ℝ) (ω.2 j).2) +
              (∑ j : Fin (k + 1),
                if randWeightedConformalPVal w V (fun i : Fin (k + 1) ↦ ω.1 i)
                    (ω.2 j).1.1.1 (ω.2 j).1.2 (ω.2 j).2 ≤ 1 / 2 then (1 : ℝ) else 0) ≤
              (k + 1 : ℕ) := by
          have h_each :
              (∑ j : Fin (k + 1), (Ioi (1 / 2 : ℝ)).indicator (1 : ℝ → ℝ) (ω.2 j).2) +
                (∑ j : Fin (k + 1),
                  if randWeightedConformalPVal w V (fun i : Fin (k + 1) ↦ ω.1 i)
                      (ω.2 j).1.1.1 (ω.2 j).1.2 (ω.2 j).2 ≤ 1 / 2 then (1 : ℝ) else 0) ≤
                ∑ _ : Fin (k + 1), (1 : ℝ) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_le_sum fun j _ ↦ ?_
            by_cases huj : (ω.2 j).2 ∈ Ioi (1 / 2 : ℝ)
            · rw [indicator_of_mem huj, Pi.one_apply,
                ite_eq_right_iff.mpr fun h ↦ absurd h (h_pt j huj), add_zero]
            · rw [indicator_of_notMem huj, zero_add]
              split_ifs <;> norm_num
          simpa using h_each
        have h_diff : ((k + 1 : ℕ) : ℝ)⁻¹ *
            (∑ j : Fin (k + 1), (Ioi (1 / 2 : ℝ)).indicator (1 : ℝ → ℝ) (ω.2 j).2) ≤
            1 - ((k + 1 : ℕ) : ℝ)⁻¹ * (∑ j : Fin (k + 1),
              if randWeightedConformalPVal w V (fun i : Fin (k + 1) ↦ ω.1 i)
                  (ω.2 j).1.1.1 (ω.2 j).1.2 (ω.2 j).2 ≤ 1 / 2 then (1 : ℝ) else 0) := by
          have hmul := mul_le_mul_of_nonneg_left h_sum_compl
            (show (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ)⁻¹ by positivity)
          rw [mul_add, inv_mul_cancel₀ (by positivity)] at hmul
          linarith
        exact h_diff.trans ((neg_sub _ _).symm.trans_le (neg_le_abs _))
      · have hg0 : g k ω = 0 := by simp [g, g_test, hC_mem]
        rw [hg0]
        exact (abs_nonneg _).trans (le_csSup h_bdd ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩)
    · have hg0 : g k ω = 0 := by simp [g, hA_mem]
      rw [hg0]
      exact (abs_nonneg _).trans (le_csSup h_bdd ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩)
  have hg_tendsto_ae : ∀ᵐ ω ∂(μ_cal.prod μ_test), Tendsto (fun k : ℕ ↦ g k ω) atTop (𝓝 0) := by
    filter_upwards [h_tendsto] with ω hω
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (hω.comp (tendsto_id.prodMk tendsto_id)) (fun k ↦ hg_nonneg k ω) (fun k ↦ hg_le_sup k ω)
  have h_int_tendsto : Tendsto (fun k : ℕ ↦ ∫ ω, g k ω ∂(μ_cal.prod μ_test)) atTop (𝓝 0) := by
    rw [← integral_zero ((ℕ → Bool × ℝ) × (ℕ → ((Bool × ℝ) × ℝ) × ℝ)) ℝ
      (μ := μ_cal.prod μ_test)]
    exact tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun k ↦ (hg_meas k).aestronglyMeasurable) (integrable_const 1)
      (fun k ↦ ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hg_nonneg k ω)]; exact hg_le_one k ω)
      hg_tendsto_ae
  have h_int_ge (k : ℕ) : (1 / 4 : ℝ) ≤ ∫ ω, g k ω ∂(μ_cal.prod μ_test) := by
    rw [show (∫ ω, g k ω ∂(μ_cal.prod μ_test)) =
        (∫ z, (A k).indicator (1 : (ℕ → Bool × ℝ) → ℝ) z ∂μ_cal) *
          ∫ t, g_test k t ∂μ_test from integral_prod_mul _ _]
    have h_cal_int : ∫ z, (A k).indicator (1 : (ℕ → Bool × ℝ) → ℝ) z ∂μ_cal =
        μ_cal.real (A k) := integral_indicator_one (hA_meas k)
    have h_test_int : ∫ t, g_test k t ∂μ_test = 1 / 2 := by
      have hae_eq : g_test k =ᵐ[μ_test] fun t ↦ ((k + 1 : ℕ) : ℝ)⁻¹ *
          ∑ j : Fin (k + 1), (Ioi (1 / 2 : ℝ)).indicator (1 : ℝ → ℝ) (t j).2 := by
        filter_upwards [hC_ae k] with t ht
        simp [g_test, ht]
      rw [integral_congr_ae hae_eq, integral_const_mul,
        integral_finset_sum_fun Finset.univ
          (f := fun (j : Fin (k + 1)) (a : ℕ → ((Bool × ℝ) × ℝ) × ℝ) ↦
            (Ioi (1 / 2 : ℝ)).indicator (1 : ℝ → ℝ) (a j).2)
          fun j _ ↦ ((integrable_const (1 : ℝ)).indicator measurableSet_Ioi).comp_measurable
            (measurable_snd.comp (measurable_pi_apply (j : ℕ)))]
      have h_each (j : Fin (k + 1)) :
          ∫ t, (Ioi (1 / 2 : ℝ)).indicator (1 : ℝ → ℝ) (t j).2 ∂μ_test = 1 / 2 := by
        have h_ind_pre : (fun t : ℕ → ((Bool × ℝ) × ℝ) × ℝ ↦
              (Ioi (1 / 2 : ℝ)).indicator (1 : ℝ → ℝ) (t j).2) =
            ((fun t : ℕ → ((Bool × ℝ) × ℝ) × ℝ ↦ (t j).2) ⁻¹' Ioi (1 / 2)).indicator 1 := rfl
        have hm_j : Measurable fun t : ℕ → ((Bool × ℝ) × ℝ) × ℝ ↦ (t j).2 :=
          measurable_snd.comp (measurable_pi_apply (j : ℕ))
        rw [h_ind_pre, integral_indicator_one (hm_j measurableSet_Ioi),
          ← map_measureReal_apply hm_j measurableSet_Ioi, htest_snd j,
          Measure.real, unitIntervalMeasure_def, Measure.restrict_apply measurableSet_Ioi]
        have h_int : Ioi (1 / 2 : ℝ) ∩ Icc 0 1 = Ioc (1 / 2) 1 := by
          ext y; simp only [mem_inter_iff, mem_Ioi, mem_Icc, mem_Ioc]
          exact ⟨fun ⟨h1, _, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, by linarith, h2⟩⟩
        rw [h_int, Real.volume_Ioc]
        norm_num
      simp_rw [h_each]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
        inv_mul_cancel₀ (by positivity), one_mul]
    rw [h_cal_int, h_test_int]
    linarith [hA_half k]
  have h_quarter_le_zero : (1 / 4 : ℝ) ≤ 0 :=
    ge_of_tendsto h_int_tendsto (Eventually.of_forall h_int_ge)
  norm_num at h_quarter_le_zero

/-- **Erratum counterexample for Appendix B.4 Lemma B.2**: on `Bool × ℝ`
with `P ≠ Q`, `IsCovariateShift P Q w`, uniformly bounded weights `w ≤ 3 / 2`, monotone score
`V _ y = y`, and constant threshold `C ≡ 1 / 2` (so `asympPValLaw Q Q_XYC V = Measure.dirac (1 / 2)`
has an atom at `1 / 2` and `asympPValCDF Q Q_XYC V (1 / 2) = 1`), uniform almost-sure convergence
of the empirical p-value CDF over `t ∈ [0, 1]` fails. -/
theorem tau_conv_atom_counterexample :
    let P : Measure (Bool × ℝ) :=
      ((1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false).prod
        unitIntervalMeasure
    let w : Bool → ℝ := fun b ↦ if b then 3 / 2 else 1 / 2
    let Q : Measure (Bool × ℝ) := P.withDensity fun z ↦ ENNReal.ofReal (w z.1)
    let V : Bool → ℝ → ℝ := fun _ y ↦ y
    let Q_XYC : Measure ((Bool × ℝ) × ℝ) := Q.map fun z ↦ (z, (1 / 2 : ℝ))
    let μ_cal : Measure (ℕ → Bool × ℝ) := Measure.infinitePi fun _ : ℕ ↦ P
    let μ_test : Measure (ℕ → ((Bool × ℝ) × ℝ) × ℝ) :=
      Measure.infinitePi fun _ : ℕ ↦ Q_XYC.prod unitIntervalMeasure
    let μ : Measure ((ℕ → Bool × ℝ) × (ℕ → ((Bool × ℝ) × ℝ) × ℝ)) := μ_cal.prod μ_test
    let Z_cal : ℕ → (ℕ → Bool × ℝ) × (ℕ → ((Bool × ℝ) × ℝ) × ℝ) → Bool × ℝ :=
      fun i ω ↦ ω.1 i
    let Z_testC : ℕ → (ℕ → Bool × ℝ) × (ℕ → ((Bool × ℝ) × ℝ) × ℝ) → (Bool × ℝ) × ℝ :=
      fun j ω ↦ (ω.2 j).1
    let U : ℕ → (ℕ → Bool × ℝ) × (ℕ → ((Bool × ℝ) × ℝ) × ℝ) → ℝ :=
      fun j ω ↦ (ω.2 j).2
    P ≠ Q ∧ IsCovariateShift P Q w ∧ (∀ x, w x ≤ 3 / 2) ∧
      IsMonotoneScore V ∧ Measurable (Function.uncurry V) ∧
      Q_XYC.map Prod.fst = Q ∧
      (∀ i, μ.map (Z_cal i) = P) ∧ iIndepFun Z_cal μ ∧
      (∀ j, μ.map (fun ω ↦ (Z_testC j ω, U j ω)) = Q_XYC.prod unitIntervalMeasure) ∧
      iIndepFun (fun j ω ↦ (Z_testC j ω, U j ω)) μ ∧
      IndepFun (fun ω i ↦ Z_cal i ω) (fun ω j ↦ (Z_testC j ω, U j ω)) μ ∧
      asympPValCDF Q Q_XYC V (1 / 2) = 1 ∧
      ¬ (∀ᵐ ω ∂μ, Tendsto (fun mn : ℕ × ℕ ↦ sSup ((Set.Icc (0 : ℝ) 1).image fun t ↦
          |((mn.1 + 1 : ℕ) : ℝ)⁻¹ * (∑ j : Fin (mn.1 + 1),
            if randWeightedConformalPVal w V (fun i : Fin (mn.2 + 1) ↦ Z_cal i ω)
                (Z_testC j ω).1.1 (Z_testC j ω).2 (U j ω) ≤ t then (1 : ℝ) else 0) -
            asympPValCDF Q Q_XYC V t|)) (atTop ×ˢ atTop) (𝓝 0)) := by
  intro P w Q V Q_XYC μ_cal μ_test μ Z_cal Z_testC U
  have hμb : IsProbabilityMeasure
      ((1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false) :=
    isProbabilityMeasure_halfBool
  obtain ⟨h_cov, hP_ne_Q, hQ_snd⟩ := covariateShift_bool_prod_snd (ν_y := unitIntervalMeasure)
  have hP_prob : IsProbabilityMeasure P := h_cov.isProbabilityMeasure_left
  have hQ_prob : IsProbabilityMeasure Q := h_cov.isProbabilityMeasure_right
  have hw_le : ∀ x, w x ≤ 3 / 2 := fun x ↦ by cases x <;> norm_num [w]
  have hV_mono : IsMonotoneScore V := fun _ _ _ hy ↦ hy
  have hV_meas : Measurable (Function.uncurry V) := measurable_snd
  have hc_meas : Measurable fun z : Bool × ℝ ↦ (z, (1 / 2 : ℝ)) :=
    measurable_id.prodMk measurable_const
  have hQ_XYC_prob : IsProbabilityMeasure Q_XYC :=
    (Measure.isProbabilityMeasure_map_iff hc_meas.aemeasurable).mpr hQ_prob
  have hQ_fst : Q_XYC.map Prod.fst = Q := by
    dsimp only [Q_XYC]
    rw [Measure.map_map measurable_fst hc_meas]
    exact Measure.map_id
  obtain ⟨hZ_cal_law, hZ_cal_indep, htest_law, htest_indep, hcal_test_indep⟩ :=
    infinitePi_prod_laws P (Q_XYC.prod unitIntervalMeasure)
  have hae_q : ∀ᵐ x : (Bool × ℝ) × ℝ ∂Q_XYC, x.2 = 1 / 2 :=
    (ae_map_iff hc_meas.aemeasurable
      (measurableSet_eq_fun measurable_snd measurable_const)).mpr (ae_of_all Q fun _ ↦ rfl)
  have h_cdf_half : asympPValCDF Q Q_XYC V (1 / 2) = 1 := by
    rw [asympPValCDF_def]
    have h_lt : Q.real {z : Bool × ℝ | z.2 < 1 / 2} = 1 / 2 := by
      have hm : {z : Bool × ℝ | z.2 < 1 / 2} = Prod.snd ⁻¹' Iio (1 / 2 : ℝ) := rfl
      rw [hm, ← map_measureReal_apply measurable_snd measurableSet_Iio]
      change (Q.map Prod.snd).real (Iio (1 / 2)) = 1 / 2
      rw [hQ_snd, Measure.real, unitIntervalMeasure_def, Measure.restrict_apply measurableSet_Iio]
      have h_int : Iio (1 / 2 : ℝ) ∩ Icc 0 1 = Ico 0 (1 / 2) := by
        ext y; simp only [mem_inter_iff, mem_Iio, mem_Icc, mem_Ico]
        exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, by linarith⟩⟩
      rw [h_int, Real.volume_Ico, sub_zero, ENNReal.toReal_ofReal (by norm_num)]
    have h_eq : Q.real {z : Bool × ℝ | z.2 = 1 / 2} = 0 := by
      have hm : {z : Bool × ℝ | z.2 = 1 / 2} = Prod.snd ⁻¹' {(1 / 2 : ℝ)} := rfl
      rw [hm, ← map_measureReal_apply measurable_snd (measurableSet_singleton _)]
      change (Q.map Prod.snd).real {1 / 2} = 0
      rw [hQ_snd, Measure.real, unitIntervalMeasure_def,
        Measure.restrict_apply (measurableSet_singleton _)]
      rw [measure_mono_null inter_subset_left (measure_singleton _), ENNReal.toReal_zero]
    have hae_le : ∀ᵐ p : ((Bool × ℝ) × ℝ) × ℝ ∂(Q_XYC.prod unitIntervalMeasure),
        limitWeightedPValCDF Q V (V p.1.1.1 p.1.2) p.2 ≤ 1 / 2 := by
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae hae_q] with p hp
      rw [limitWeightedPValCDF_def]
      dsimp only [V]
      rw [hp, h_lt, h_eq, mul_zero, add_zero]
    rw [Measure.real, le_antisymm (measure_mono (subset_univ _)) (measure_mono_ae
      (hae_le.mono fun _ hp _ ↦ hp)), measure_univ, ENNReal.toReal_one]
  refine ⟨hP_ne_Q, h_cov, hw_le, hV_mono, hV_meas, hQ_fst, hZ_cal_law, hZ_cal_indep,
    htest_law, htest_indep, hcal_test_indep, h_cdf_half, ?_⟩
  have hcal_snd (i : ℕ) : (μ_cal.map fun z : ℕ → Bool × ℝ ↦ (z i).2) = unitIntervalMeasure := by
    have hc : (fun z : ℕ → Bool × ℝ ↦ (z i).2) = Prod.snd ∘ fun z ↦ z i := rfl
    rw [hc, ← Measure.map_map measurable_snd (measurable_pi_apply i),
      Measure.infinitePi_map_eval, Measure.map_snd_prod, measure_univ, one_smul]
  have hΦ_map : μ_cal.map (fun z i ↦ ((z i).1, 1 - (z i).2)) = μ_cal := by
    have hρ_meas : Measurable fun z : Bool × ℝ ↦ (z.1, 1 - z.2) :=
      measurable_fst.prodMk (measurable_const.sub measurable_snd)
    have hP_ρ : P.map (fun z : Bool × ℝ ↦ (z.1, 1 - z.2)) = P :=
      (MeasurePreserving.prod (MeasurePreserving.id _)
        ⟨measurable_const.sub measurable_id, unitIntervalMeasure_map_one_sub⟩).map_eq
    dsimp only [μ_cal]
    rw [Measure.infinitePi_map_pi (μ := fun _ : ℕ ↦ P) fun _ ↦ hρ_meas]
    simp_rw [hP_ρ]
  have htest_fst (j : ℕ) :
      (μ_test.map fun t : ℕ → ((Bool × ℝ) × ℝ) × ℝ ↦ (t j).1) = Q_XYC := by
    have hc : (fun t : ℕ → ((Bool × ℝ) × ℝ) × ℝ ↦ (t j).1) = Prod.fst ∘ fun t ↦ t j := rfl
    rw [hc, ← Measure.map_map measurable_fst (measurable_pi_apply j),
      Measure.infinitePi_map_eval, Measure.map_fst_prod, measure_univ, one_smul]
  have htest_snd (j : ℕ) :
      (μ_test.map fun t : ℕ → ((Bool × ℝ) × ℝ) × ℝ ↦ (t j).2) = unitIntervalMeasure := by
    have hc : (fun t : ℕ → ((Bool × ℝ) × ℝ) × ℝ ↦ (t j).2) = Prod.snd ∘ fun t ↦ t j := rfl
    rw [hc, ← Measure.map_map measurable_snd (measurable_pi_apply j),
      Measure.infinitePi_map_eval, Measure.map_snd_prod, measure_univ, one_smul]
  exact tau_conv_contradiction h_cov.measurable_weight h_cov.weight_pos h_cdf_half hae_q
    μ_cal hcal_snd hΦ_map μ_test htest_fst htest_snd

end TauConvAtomCounterexample

end Papers.arxiv_2307_09291
