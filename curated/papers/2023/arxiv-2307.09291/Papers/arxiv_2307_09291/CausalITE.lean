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

public import PaperLib.Statistics.Causal.PotentialOutcome
public import Papers.arxiv_2307_09291.EstimatedWeightsFDR
public import Papers.arxiv_2307_09291.WeightedBH

import TauCeti.Probability.Independence.Conditional

/-!
# Selective Inference for Individual Treatment Effects (Section 5)

This module formalizes Section 5 (`ite.tex`) of Jin and Candès (`arXiv:2307.09291v1`) under
standard Lean axioms on the canonical potential-outcomes API in
`PaperLib.Statistics.Causal.PotentialOutcome`:

1. **Covariate shift induced by strong ignorability (`ite.tex:122-128`, Assumption 5.2
   `\label{assump:ignor}`)**:
   - `iteWeight π e x := (π * (1 - e x)) / ((1 - π) * e x)`.
   - `iteCovariateShift_of_isUnconfounded`: under `ProbabilityTheory.IsUnconfounded` with
     propensity score `e` matching `ProbabilityTheory.propensityScore`, the treated `(X, O(1))`
     law `P` and control counterfactual `(X, O(1))` law `Q` satisfy `IsCovariateShift P Q
     (iteWeight π e)`.
   - `iteCovariateShift_of_indepFun`: in a completely randomized experiment, `P = Q` and
     `IsCovariateShift P Q (fun _ ↦ 1)`.
2. **Completely randomized experiments (Corollary 5.1 `\label{cor:ite_randomized}`)**:
   - `ite_randomized_bh_fdr_le`: unconditional FDR control `≤ q` for Benjamini--Hochberg applied
     to randomized unweighted conformal p-values via Theorem A.2 (`bhWeightedFDR`, `w ≡ 1`).
   - `ite_randomized_wcsTieDtm_fdr_le`: unconditional FDR control `≤ q` via Algorithm 1 (`w ≡ 1`).
3. **Stratified randomization and observational studies (Corollaries 5.3 & 5.4)**:
   - `ite_weight_tieDtm_fdr_le`, `ite_weight_tieHomo_fdr_le`, `ite_weight_tieHete_fdr_le`:
     Corollary 5.3 under proportional known propensity weights
     `c * (1 - e x) / e x` (`0 < c`) via weight scale invariance and Theorem 3.1.
   - `propensityOddsRatioSup`, `ite_estPropensity_tieDtm_fdr_le`: repaired Corollary 5.4
     (`ite.tex:150-162`) under estimated propensities `e_hat` via Theorem 3.5.
4. **Source erratum and non-vacuity witness**:
   - **Erratum 4 (`ite.tex:159`)**: `ite_propensity_ratio_typo_counterexample` refutes the
     missing-parentheses ratio `(1 - e(x) e_hat(x)) / (e(x)(1 - e_hat(x)))`.
   - `ite_weight_witness_fin2`: genuine `[Nontrivial]` `Fin 2` super-population witness on
     `(Bool × Bool) × ℝ` with `P ≠ Q` (`e true = 3 / 4`, `e false = 1 / 4`), `IsUnconfounded`,
     and Corollary 5.3 FDR control.

## Source correspondence

- Section 5.1, Corollary 5.1 (`\label{cor:ite_randomized}`, `ite.tex:64-86`):
  `iteCovariateShift_of_indepFun`, `ite_randomized_bh_fdr_le`, `ite_randomized_wcsTieDtm_fdr_le`.
- Section 5.2, Assumption 5.2 (`\label{assump:ignor}`, `ite.tex:100-128`), Corollary 5.3
  (`\label{cor:ite_weight}`, `ite.tex:131-140`), and Corollary 5.4 (`ite.tex:150-162`):
  `iteWeight`, `iteCovariateShift_of_isUnconfounded`, `ite_weight_tieDtm_fdr_le`,
  `ite_weight_tieHomo_fdr_le`, `ite_weight_tieHete_fdr_le`, `propensityOddsRatioSup`,
  `ite_estPropensity_tieDtm_fdr_le`.

## Formalization Notes

- **Erratum 4 (`ite.tex:159`, Corollary 5.4)**: `ite_propensity_ratio_typo_counterexample` proves
  `(1 - e(x) * e_hat(x)) / (e(x) * (1 - e_hat(x)))` evaluates to `3 ≠ 1` when `e = e_hat = 1 / 2`
  and `7 / 4 < 4` when `e = 2 / 3`, `e_hat = 1 / 3` instead of the true odds ratio
  `((1 - e(x)) * e_hat(x)) / (e(x) * (1 - e_hat(x)))`.
-/

public section

open MeasureTheory ProbabilityTheory Set Statistics Filter
open scoped ENNReal NNReal Finset

namespace Papers.arxiv_2307_09291

section CovariateShiftFromIgnorability

/-- Covariate-shift density ratio `(π * (1 - e x)) / ((1 - π) * e x)` between treated (`T = 1`)
and control (`T = 0`) populations under strong ignorability (`ite.tex:125`). -/
@[expose] noncomputable def iteWeight {𝒳 : Type*} (π : ℝ) (e : 𝒳 → ℝ) (x : 𝒳) : ℝ :=
  (π * (1 - e x)) / ((1 - π) * e x)

/-- Definitional equality for `iteWeight`. -/
theorem iteWeight_def {𝒳 : Type*} (π : ℝ) (e : 𝒳 → ℝ) (x : 𝒳) :
    iteWeight π e x = (π * (1 - e x)) / ((1 - π) * e x) :=
  rfl

private lemma measurable_iteWeight {𝒳 : Type*} [MeasurableSpace 𝒳] (π : ℝ)
    {e : 𝒳 → ℝ} (he : Measurable e) :
    Measurable (iteWeight π e) :=
  (measurable_const.mul (measurable_const.sub he)).div (measurable_const.mul he)

private lemma iteWeight_pos {𝒳 : Type*} {π : ℝ} (hπ0 : 0 < π) (hπ1 : π < 1)
    {e : 𝒳 → ℝ} (he : ∀ x, 0 < e x ∧ e x < 1) (x : 𝒳) :
    0 < iteWeight π e x := by
  have h1 : 0 < 1 - π := sub_pos.mpr hπ1
  have h2 : 0 < e x := (he x).1
  have h3 : 0 < 1 - e x := sub_pos.mpr (he x).2
  rw [iteWeight_def]
  positivity

private lemma measure_cond_true_false_pos {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {A : Ω → Bool} (hA : Measurable A)
    (hπ_pos : 0 < μ {ω | A ω = true}) (hπ_lt : μ {ω | A ω = true} < 1) :
    μ {ω | A ω = true} ≠ 0 ∧ μ {ω | A ω = false} ≠ 0 := by
  refine ⟨hπ_pos.ne', ?_⟩
  have hS₁ : MeasurableSet {ω | A ω = true} := hA (measurableSet_singleton true)
  have hcompl : {ω | A ω = true}ᶜ = {ω | A ω = false} := by
    ext ω; cases h : A ω <;> simp [h]
  rw [← hcompl, measure_compl hS₁ (measure_ne_top μ _), measure_univ]
  exact (tsub_pos_of_lt hπ_lt).ne'

private lemma real_true_lt_one {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {A : Ω → Bool} (hA : Measurable A)
    (hπ_pos : 0 < μ {ω | A ω = true}) (hπ_lt : μ {ω | A ω = true} < 1) :
    0 < μ.real {ω | A ω = true} ∧ μ.real {ω | A ω = true} < 1 := by
  obtain ⟨hS₁_ne, hS₀_ne⟩ := measure_cond_true_false_pos hA hπ_pos hπ_lt
  have hS₁_meas : MeasurableSet {ω | A ω = true} := hA (measurableSet_singleton true)
  have hcompl : {ω | A ω = true}ᶜ = {ω | A ω = false} := by
    ext ω; cases h : A ω <;> simp [h]
  have h0_pos : 0 < μ.real {ω | A ω = false} := ENNReal.toReal_pos hS₀_ne (measure_ne_top μ _)
  have hsum := measureReal_union (μ := μ) disjoint_compl_right hS₁_meas.compl
  rw [Set.union_compl_self, probReal_univ, hcompl] at hsum
  exact ⟨ENNReal.toReal_pos hS₁_ne (measure_ne_top μ _), by linarith⟩

/-- Completely randomized treatment assignment `IndepFun A (fun ω ↦ (X ω, O true ω)) μ` yields
`P = Q` and `IsCovariateShift P Q (fun _ ↦ 1)` (`ite.tex:69`). -/
theorem iteCovariateShift_of_indepFun {𝒳 𝒴 Ω : Type*}
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → 𝒳} {O : Bool → Ω → 𝒴} {A : Ω → Bool}
    (hX : Measurable X) (hO₁ : Measurable (O true)) (hA : Measurable A)
    (hπ_pos : 0 < μ {ω | A ω = true}) (hπ_lt : μ {ω | A ω = true} < 1)
    (hind : IndepFun A (fun ω ↦ (X ω, O true ω)) μ) :
    let P := (μ[|{ω | A ω = true}]).map (fun ω ↦ (X ω, O true ω))
    let Q := (μ[|{ω | A ω = false}]).map (fun ω ↦ (X ω, O true ω))
    P = Q ∧ IsCovariateShift P Q (fun _ ↦ 1) := by
  intro P Q
  obtain ⟨hS₁_ne, hS₀_ne⟩ := measure_cond_true_false_pos hA hπ_pos hπ_lt
  have _ : IsProbabilityMeasure (μ[|{ω | A ω = true}]) := cond_isProbabilityMeasure hS₁_ne
  have _ : IsProbabilityMeasure (μ[|{ω | A ω = false}]) := cond_isProbabilityMeasure hS₀_ne
  have hXO : Measurable fun ω ↦ (X ω, O true ω) := hX.prodMk hO₁
  have hP_prob : IsProbabilityMeasure P :=
    (Measure.isProbabilityMeasure_map_iff hXO.aemeasurable).mpr inferInstance
  have hAt_meas : MeasurableSet {ω | A ω = true} := hA (measurableSet_singleton true)
  have hAf_meas : MeasurableSet {ω | A ω = false} := hA (measurableSet_singleton false)
  have h_eq : P = Q := by
    refine Measure.ext fun S hS ↦ ?_
    have h1 := hind.measure_inter_preimage_eq_mul {true} S (measurableSet_singleton true) hS
    have h0 := hind.measure_inter_preimage_eq_mul {false} S (measurableSet_singleton false) hS
    have hm1 : μ ({ω | A ω = true} ∩ (fun ω ↦ (X ω, O true ω)) ⁻¹' S) =
        μ {ω | A ω = true} * μ ((fun ω ↦ (X ω, O true ω)) ⁻¹' S) := h1
    have hm0 : μ ({ω | A ω = false} ∩ (fun ω ↦ (X ω, O true ω)) ⁻¹' S) =
        μ {ω | A ω = false} * μ ((fun ω ↦ (X ω, O true ω)) ⁻¹' S) := h0
    dsimp only [P, Q]
    rw [Measure.map_apply hXO hS, Measure.map_apply hXO hS,
      cond_apply hAt_meas, cond_apply hAf_meas, hm1, hm0, ← mul_assoc, ← mul_assoc,
      ENNReal.inv_mul_cancel hS₁_ne (measure_ne_top μ _),
      ENNReal.inv_mul_cancel hS₀_ne (measure_ne_top μ _)]
  refine ⟨h_eq, h_eq ▸ IsCovariateShift.refl P⟩

/-- Under strong ignorability (`Assumption 5.2`, `ProbabilityTheory.IsUnconfounded`), the
conditional law `P` of `(X, O(1))` given `T = 1` and `Q` given `T = 0` satisfy
`IsCovariateShift P Q (iteWeight π e)` (`ite.tex:125`). -/
theorem iteCovariateShift_of_isUnconfounded {𝒳 𝒴 Ω : Type*}
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [instΩ : MeasurableSpace Ω] [StandardBorelSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → 𝒳} {O : Bool → Ω → 𝒴} {A : Ω → Bool}
    (hX : Measurable X) (hO₀ : Measurable (O false)) (hO₁ : Measurable (O true)) (hA : Measurable A)
    (hUnc : IsUnconfounded A (O false) (O true) (MeasurableSpace.comap X inferInstance)
      hX.comap_le μ)
    {e : 𝒳 → ℝ} (he_meas : Measurable e) (he_bounds : ∀ x, 0 < e x ∧ e x < 1)
    (he_ae : (fun ω ↦ e (X ω)) =ᵐ[μ]
      propensityScore A (MeasurableSpace.comap X inferInstance) μ)
    (hπ_pos : 0 < μ {ω | A ω = true}) (hπ_lt : μ {ω | A ω = true} < 1) :
    let π := μ.real {ω | A ω = true}
    let P := (μ[|{ω | A ω = true}]).map (fun ω ↦ (X ω, O true ω))
    let Q := (μ[|{ω | A ω = false}]).map (fun ω ↦ (X ω, O true ω))
    IsCovariateShift P Q (iteWeight π e) := by
  intro π P Q
  obtain ⟨hS₁_ne, hS₀_ne⟩ := measure_cond_true_false_pos hA hπ_pos hπ_lt
  obtain ⟨hπ0, hπ1⟩ := real_true_lt_one hA hπ_pos hπ_lt
  have _ : IsProbabilityMeasure (μ[|{ω | A ω = true}]) := cond_isProbabilityMeasure hS₁_ne
  have _ : IsProbabilityMeasure (μ[|{ω | A ω = false}]) := cond_isProbabilityMeasure hS₀_ne
  have hXO : Measurable fun ω ↦ (X ω, O true ω) := hX.prodMk hO₁
  have hP_prob : IsProbabilityMeasure P :=
    (Measure.isProbabilityMeasure_map_iff hXO.aemeasurable).mpr inferInstance
  have hQ_prob : IsProbabilityMeasure Q :=
    (Measure.isProbabilityMeasure_map_iff hXO.aemeasurable).mpr inferInstance
  have hS₁_meas : MeasurableSet {ω | A ω = true} := hA (measurableSet_singleton true)
  have hS₀_meas : MeasurableSet {ω | A ω = false} := hA (measurableSet_singleton false)
  have hcompl : {ω | A ω = true}ᶜ = {ω | A ω = false} := by ext ω; cases h : A ω <;> simp [h]
  have hw_meas : Measurable (iteWeight π e) := measurable_iteWeight π he_meas
  have hw_pos : ∀ x, 0 < iteWeight π e x := iteWeight_pos hπ0 hπ1 he_bounds
  refine ⟨hP_prob, hQ_prob, hw_meas, hw_pos, ?_⟩
  have h1_sub_π : μ.real {ω | A ω = false} = 1 - π := by
    have hsum := measureReal_union (μ := μ) disjoint_compl_right hS₁_meas.compl
    rw [Set.union_compl_self, probReal_univ, hcompl] at hsum
    linarith
  refine Measure.ext fun S hS ↦ ?_
  let B : ℕ → Set (𝒳 × 𝒴) := fun N ↦ {z | ((N : ℝ) + 1)⁻¹ ≤ e z.1}
  have hB_meas (N : ℕ) : MeasurableSet (B N) :=
    measurableSet_le measurable_const (he_meas.comp measurable_fst)
  let SN : ℕ → Set (𝒳 × 𝒴) := fun N ↦ S ∩ B N
  have hSN_mono : Monotone SN := fun M N hMN z hz ↦
    ⟨hz.1, ((inv_anti₀ (by positivity : (0 : ℝ) < (M : ℝ) + 1)
      (by exact_mod_cast Nat.add_le_add_right hMN 1)).trans hz.2)⟩
  have hSN_union : ⋃ N : ℕ, SN N = S := by
    ext z; constructor
    · rintro ⟨_, ⟨N, rfl⟩, hz⟩; exact hz.1
    · intro hzS
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt (he_bounds z.1).1
      rw [one_div] at hN
      exact Set.mem_iUnion.mpr ⟨N, hzS, hN.le⟩
  rw [← hSN_union, hSN_mono.measure_iUnion, hSN_mono.measure_iUnion]
  refine iSup_congr fun N ↦ ?_
  have hSN_meas : MeasurableSet (SN N) := hS.inter (hB_meas N)
  let EN : Set Ω := (fun ω ↦ (X ω, O true ω)) ⁻¹' SN N
  have hEN_meas : MeasurableSet EN := hSN_meas.preimage hXO
  let C : ℝ := (π / (1 - π)) * ((N : ℝ) + 1)
  have hw_bd (z : 𝒳 × 𝒴) (hz : z ∈ SN N) : iteWeight π e z.1 ≤ C := by
    have h1 : 1 - e z.1 ≤ 1 := by linarith [(he_bounds z.1).1]
    have hz2 : ((N : ℝ) + 1)⁻¹ ≤ e z.1 := hz.2
    have hdiv : (e z.1)⁻¹ ≤ (N : ℝ) + 1 :=
      (inv_le_comm₀ (by positivity) (he_bounds z.1).1).mp hz2
    have h1π_pos : 0 < 1 - π := sub_pos.mpr hπ1
    have h1e_nn : 0 ≤ 1 - e z.1 := sub_nonneg.mpr (he_bounds z.1).2.le
    calc iteWeight π e z.1
      = (π / (1 - π)) * ((1 - e z.1) * (e z.1)⁻¹) := by
          rw [iteWeight_def, div_eq_mul_inv, mul_inv]; ring
    _ ≤ (π / (1 - π)) * (1 * ((N : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul h1 hdiv (inv_nonneg.mpr (he_bounds z.1).1.le) zero_le_one)
          (div_nonneg hπ0.le h1π_pos.le)
    _ = C := by ring
  have h_wd_lt_top : (P.withDensity (fun z ↦ ENNReal.ofReal (iteWeight π e z.1))) (SN N) ≠ ⊤ := by
    rw [withDensity_apply _ hSN_meas]
    have h_mono := setLIntegral_mono_ae
      (f := fun z ↦ ENNReal.ofReal (iteWeight π e z.1)) (g := fun _ ↦ ENNReal.ofReal C)
      measurable_const.aemeasurable
      (ae_of_all P fun z hz ↦ ENNReal.ofReal_le_ofReal (hw_bd z hz))
    exact ne_of_lt (h_mono.trans_lt (by
      rw [setLIntegral_const]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top P _)))
  rw [← ENNReal.ofReal_toReal h_wd_lt_top, ← ENNReal.ofReal_toReal (measure_ne_top Q _)]
  congr 1
  change Q.real (SN N) = (P.withDensity (fun z ↦ ENNReal.ofReal (iteWeight π e z.1))).real (SN N)
  let f : Ω → ℝ := EN.indicator fun ω ↦ iteWeight π e (X ω)
  have hf_int : Integrable f μ := by
    refine Integrable.of_bound ((hw_meas.comp hX).stronglyMeasurable.indicator
      hEN_meas).aestronglyMeasurable C (ae_of_all μ fun ω ↦ ?_)
    by_cases hω : ω ∈ EN
    · simp only [f, Set.indicator_of_mem hω, Real.norm_of_nonneg (hw_pos _).le]
      exact hw_bd _ hω
    · simp only [f, Set.indicator_of_notMem hω, norm_zero]; positivity
  have h1t_int : Integrable ({ω | A ω = true}.indicator (fun _ ↦ (1 : ℝ))) μ :=
    (integrable_const 1).indicator hS₁_meas
  have h1f_int : Integrable ({ω | A ω = false}.indicator (fun _ ↦ (1 : ℝ))) μ :=
    (integrable_const 1).indicator hS₀_meas
  have hf1t_int : Integrable (fun ω ↦ f ω * {ω | A ω = true}.indicator (fun _ ↦ (1 : ℝ)) ω) μ := by
    simpa only [mul_comm] using hf_int.bdd_mul h1t_int.aestronglyMeasurable (ae_of_all μ fun ω ↦ by
      simpa only [norm_one] using norm_indicator_le_norm_self (fun _ ↦ (1 : ℝ)) ω)
  let g₁ : Ω → ℝ := EN.indicator fun _ ↦ (1 : ℝ)
  have hg₁_int : Integrable g₁ μ := (integrable_const 1).indicator hEN_meas
  have hg₁f_int :
      Integrable (fun ω ↦ g₁ ω * {ω | A ω = false}.indicator (fun _ ↦ (1 : ℝ)) ω) μ := by
    simpa only [mul_comm] using hg₁_int.bdd_mul h1f_int.aestronglyMeasurable (ae_of_all μ fun ω ↦ by
      simpa only [norm_one] using norm_indicator_le_norm_self (fun _ ↦ (1 : ℝ)) ω)
  have h_wd_real :
      (P.withDensity (fun z ↦ ENNReal.ofReal (iteWeight π e z.1))).real (SN N) =
        π⁻¹ * ∫ ω, f ω * {ω | A ω = true}.indicator (fun _ ↦ (1 : ℝ)) ω ∂μ := by
    have h_int_sn : IntegrableOn (fun z ↦ iteWeight π e z.1) (SN N) P :=
      IntegrableOn.of_bound (measure_lt_top P _)
        (hw_meas.comp measurable_fst).aestronglyMeasurable C
        (ae_restrict_of_forall_mem hSN_meas fun z hz ↦ by
          rw [Real.norm_of_nonneg (hw_pos z.1).le]; exact hw_bd z hz)
    have h_map_int :
        (P.withDensity (fun z ↦ ENNReal.ofReal (iteWeight π e z.1))).real (SN N) =
          ∫ z in SN N, iteWeight π e z.1 ∂P := by
      have h_ofReal := ofReal_integral_eq_lintegral_ofReal h_int_sn
        (ae_restrict_of_forall_mem hSN_meas fun z _ ↦ (hw_pos z.1).le)
      rw [Measure.real, withDensity_apply _ hSN_meas, ← h_ofReal,
        ENNReal.toReal_ofReal (setIntegral_nonneg hSN_meas fun z _ ↦ (hw_pos z.1).le)]
    rw [h_map_int]
    have h_p_eq : ∫ z in SN N, iteWeight π e z.1 ∂P =
        ∫ ω in EN, iteWeight π e (X ω) ∂(μ[|{ω | A ω = true}]) := by
      dsimp only [P]
      exact setIntegral_map hSN_meas (hw_meas.comp measurable_fst).aestronglyMeasurable
        hXO.aemeasurable
    rw [h_p_eq, ProbabilityTheory.cond, Measure.restrict_smul, integral_smul_measure,
      Measure.restrict_restrict hEN_meas, smul_eq_mul, ENNReal.toReal_inv, ← Measure.real]
    congr 1
    rw [← integral_indicator (hEN_meas.inter hS₁_meas)]
    refine integral_congr_ae (ae_of_all μ fun ω ↦ ?_)
    by_cases hωE : ω ∈ EN <;> by_cases hωA : A ω = true <;>
      simp [f, Set.indicator, hωE, hωA]
  have hQ_real : Q.real (SN N) =
      (1 - π)⁻¹ * ∫ ω, g₁ ω * {ω | A ω = false}.indicator (fun _ ↦ (1 : ℝ)) ω ∂μ := by
    have h1 : Q.real (SN N) = (1 - π)⁻¹ * μ.real (EN ∩ {ω | A ω = false}) := by
      dsimp only [Q]
      rw [Measure.real, Measure.map_apply hXO hSN_meas, cond_apply hS₀_meas, Set.inter_comm,
        ENNReal.toReal_mul, ENNReal.toReal_inv, ← Measure.real, h1_sub_π, ← Measure.real]
    rw [h1]
    congr 1
    have h_ind : (fun ω ↦ g₁ ω * {ω | A ω = false}.indicator (fun _ ↦ (1 : ℝ)) ω) =
        (EN ∩ {ω | A ω = false}).indicator (fun _ ↦ (1 : ℝ)) := by
      ext ω; by_cases h1 : ω ∈ EN <;> by_cases h2 : A ω = false <;>
        simp [g₁, Set.indicator, h1, h2]
    rw [h_ind, integral_indicator (hEN_meas.inter hS₀_meas), setIntegral_const, smul_eq_mul,
      mul_one]
  have ⟨h_pull_true, h_pull_false⟩ :
      (∫ ω, f ω * {ω | A ω = true}.indicator (fun _ ↦ (1 : ℝ)) ω ∂μ =
        ∫ ω in EN, iteWeight π e (X ω) * e (X ω) ∂μ) ∧
      (∫ ω, g₁ ω * {ω | A ω = false}.indicator (fun _ ↦ (1 : ℝ)) ω ∂μ =
        ∫ ω in EN, (1 - e (X ω)) ∂μ) := by
    let mX := MeasurableSpace.comap X inferInstance
    let mO := MeasurableSpace.comap (fun ω ↦ (O false ω, O true ω)) inferInstance
    have hmO : mO ≤ instΩ := (hO₀.prodMk hO₁).comap_le
    have hmX : mX ≤ instΩ := hX.comap_le
    have hmOX : mO ⊔ mX ≤ instΩ := sup_le hmO hmX
    have h_drop_true :
        μ[{ω | A ω = true}.indicator (fun _ ↦ (1 : ℝ)) | mO ⊔ mX] =ᵐ[μ] fun ω ↦ e (X ω) :=
      (TauCeti.Probability.condExp_indicator_sup_eq_of_condIndep hmO hmX hA.comap_le
        (isUnconfounded_iff.mp hUnc).symm ⟨{true}, measurableSet_singleton true, rfl⟩).trans
        he_ae.symm
    have h_drop_false :
        μ[{ω | A ω = false}.indicator (fun _ ↦ (1 : ℝ)) | mO ⊔ mX] =ᵐ[μ] fun ω ↦ 1 - e (X ω) :=
      (TauCeti.Probability.condExp_indicator_sup_eq_of_condIndep hmO hmX hA.comap_le
        (isUnconfounded_iff.mp hUnc).symm ⟨{false}, measurableSet_singleton false, rfl⟩).trans
        ((condExp_indicator_false_ae_eq_one_sub_propensityScore hmX hA).trans
          (EventuallyEq.sub EventuallyEq.rfl he_ae.symm))
    have hEN_mOX : MeasurableSet[mO ⊔ mX] EN := by
      have hX_mOX : Measurable[mO ⊔ mX] X := (comap_measurable X).mono le_sup_right le_rfl
      have hO₁_mOX : Measurable[mO ⊔ mX] (O true) :=
        (measurable_snd.comp (comap_measurable fun ω ↦ (O false ω, O true ω))).mono
          le_sup_left le_rfl
      exact hSN_meas.preimage (hX_mOX.prodMk hO₁_mOX)
    have hf_mOX : StronglyMeasurable[mO ⊔ mX] f :=
      (hw_meas.comp ((comap_measurable X).mono le_sup_right le_rfl)).stronglyMeasurable.indicator
        hEN_mOX
    have hg₁_mOX : StronglyMeasurable[mO ⊔ mX] g₁ := stronglyMeasurable_const.indicator hEN_mOX
    refine ⟨?_, ?_⟩
    · rw [← integral_condExp hmOX
        (f := fun ω ↦ f ω * {ω | A ω = true}.indicator (fun _ ↦ (1 : ℝ)) ω)]
      have h_ce :
          μ[fun ω ↦ f ω * {ω | A ω = true}.indicator (fun _ ↦ (1 : ℝ)) ω | mO ⊔ mX] =ᵐ[μ]
            fun ω ↦ f ω * e (X ω) :=
        (condExp_mul_of_stronglyMeasurable_left hf_mOX hf1t_int h1t_int).trans
          (EventuallyEq.mul EventuallyEq.rfl h_drop_true)
      rw [integral_congr_ae h_ce, ← integral_indicator hEN_meas]
      refine integral_congr_ae (ae_of_all μ fun ω ↦ ?_)
      by_cases hω : ω ∈ EN <;> simp [f, Set.indicator, hω]
    · rw [← integral_condExp hmOX
        (f := fun ω ↦ g₁ ω * {ω | A ω = false}.indicator (fun _ ↦ (1 : ℝ)) ω)]
      have h_ce :
          μ[fun ω ↦ g₁ ω * {ω | A ω = false}.indicator (fun _ ↦ (1 : ℝ)) ω | mO ⊔ mX] =ᵐ[μ]
            fun ω ↦ g₁ ω * (1 - e (X ω)) :=
        (condExp_mul_of_stronglyMeasurable_left hg₁_mOX hg₁f_int h1f_int).trans
          (EventuallyEq.mul EventuallyEq.rfl h_drop_false)
      rw [integral_congr_ae h_ce, ← integral_indicator hEN_meas]
      refine integral_congr_ae (ae_of_all μ fun ω ↦ ?_)
      by_cases hω : ω ∈ EN <;> simp [g₁, Set.indicator, hω]
  rw [hQ_real, h_wd_real, h_pull_true, h_pull_false, ← integral_const_mul, ← integral_const_mul]
  refine setIntegral_congr_fun hEN_meas fun ω _ ↦ ?_
  have he_pos : e (X ω) ≠ 0 := (he_bounds (X ω)).1.ne'
  have h1π : 1 - π ≠ 0 := (sub_pos.mpr hπ1).ne'
  have hπ_ne : π ≠ 0 := hπ0.ne'
  rw [iteWeight_def]
  field_simp [hπ_ne, h1π, he_pos]

end CovariateShiftFromIgnorability

section ProductIndependence

private lemma iIndepFun_ite_sample {𝒳 𝒴 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    {n m : ℕ} {P : Measure (𝒳 × 𝒴)} {Q_joint : Measure ((𝒳 × 𝒴) × 𝒴)}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q_joint] (j : Fin m) :
    iIndepFun (fun (k : Fin n ⊕ Fin m)
        (ω : (Fin n → 𝒳 × 𝒴) × (Fin m → (𝒳 × 𝒴) × 𝒴)) ↦
      Sum.elim (fun i ↦ ω.1 i)
        (fun l ↦ if l = j then (ω.2 j).1 else ((ω.2 l).1.1, (ω.2 l).2)) k)
      ((Measure.pi fun _ : Fin n ↦ P).prod (Measure.pi fun _ : Fin m ↦ Q_joint)) := by
  let μ : Measure ((Fin n → 𝒳 × 𝒴) × (Fin m → (𝒳 × 𝒴) × 𝒴)) :=
    (Measure.pi fun _ : Fin n ↦ P).prod (Measure.pi fun _ : Fin m ↦ Q_joint)
  have hi1 : iIndepFun (fun i (f : Fin n → 𝒳 × 𝒴) ↦ f i) (Measure.pi fun _ ↦ P) :=
    iIndepFun_pi fun _ ↦ measurable_id.aemeasurable
  have hi2 : iIndepFun (fun l (f : Fin m → (𝒳 × 𝒴) × 𝒴) ↦ f l) (Measure.pi fun _ ↦ Q_joint) :=
    iIndepFun_pi fun _ ↦ measurable_id.aemeasurable
  let g_test : Fin m → (𝒳 × 𝒴) × 𝒴 → 𝒳 × 𝒴 := fun l z ↦
    if l = j then z.1 else (z.1.1, z.2)
  have hg_test (l : Fin m) : Measurable (g_test l) := by
    by_cases hlj : l = j
    · simp only [g_test, hlj, ↓reduceIte]; exact measurable_fst
    · simp only [g_test, hlj, ↓reduceIte]
      exact (measurable_fst.comp measurable_fst).prodMk measurable_snd
  have hi2' : iIndepFun (fun l (f : Fin m → (𝒳 × 𝒴) × 𝒴) ↦ g_test l (f l))
      (Measure.pi fun _ ↦ Q_joint) :=
    hi2.comp g_test hg_test
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets hsets
  let S₁ : Finset (Fin n) := S.preimage Sum.inl Sum.inl_injective.injOn
  let S₂ : Finset (Fin m) := S.preimage Sum.inr Sum.inr_injective.injOn
  let A₁ : Set (Fin n → 𝒳 × 𝒴) := ⋂ i ∈ S₁, (fun f ↦ f i) ⁻¹' sets (Sum.inl i)
  let A₂ : Set (Fin m → (𝒳 × 𝒴) × 𝒴) := ⋂ l ∈ S₂, (fun f ↦ g_test l (f l)) ⁻¹' sets (Sum.inr l)
  have hA₁ : MeasurableSet A₁ := Finset.measurableSet_biInter S₁ fun i hi ↦
    (measurable_pi_apply i) (hsets _ (Finset.mem_preimage.mp hi))
  have hA₂ : MeasurableSet A₂ := Finset.measurableSet_biInter S₂ fun l hl ↦
    ((hg_test l).comp (measurable_pi_apply l)) (hsets _ (Finset.mem_preimage.mp hl))
  have hinter :
      (⋂ k ∈ S, (fun ω : (Fin n → 𝒳 × 𝒴) × (Fin m → (𝒳 × 𝒴) × 𝒴) ↦
          Sum.elim (fun i ↦ ω.1 i)
            (fun l ↦ if l = j then (ω.2 j).1 else ((ω.2 l).1.1, (ω.2 l).2)) k) ⁻¹' sets k) =
        A₁ ×ˢ A₂ := by
    ext ω
    simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_prod, A₁, A₂]
    constructor
    · intro hω
      refine ⟨fun i hi ↦ hω (Sum.inl i) (Finset.mem_preimage.mp hi), fun l hl ↦ ?_⟩
      by_cases hlj : l = j <;>
        simpa [g_test, hlj] using hω (Sum.inr l) (Finset.mem_preimage.mp hl)
    · rintro ⟨h1, h2⟩ k hk
      cases k with
      | inl i => exact h1 i (Finset.mem_preimage.mpr hk)
      | inr l =>
          by_cases hlj : l = j <;>
            simpa [g_test, hlj] using h2 l (Finset.mem_preimage.mpr hk)
  rw [hinter, Measure.prod_prod]
  have hp1 := (iIndepFun_iff_measure_inter_preimage_eq_mul.mp hi1) S₁
    fun i hi ↦ hsets _ (Finset.mem_preimage.mp hi)
  have hp2 := (iIndepFun_iff_measure_inter_preimage_eq_mul.mp hi2') S₂
    fun l hl ↦ hsets _ (Finset.mem_preimage.mp hl)
  rw [hp1, hp2]
  have hm₁ (i : Fin n) :
      (Measure.pi fun _ : Fin n ↦ P) ((fun f ↦ f i) ⁻¹' sets (Sum.inl i)) =
        μ ((fun ω : (Fin n → 𝒳 × 𝒴) × (Fin m → (𝒳 × 𝒴) × 𝒴) ↦
          Sum.elim (fun i ↦ ω.1 i)
            (fun l ↦ if l = j then (ω.2 j).1 else ((ω.2 l).1.1, (ω.2 l).2))
            (Sum.inl i)) ⁻¹' sets (Sum.inl i)) := by
    have : ((fun ω : (Fin n → 𝒳 × 𝒴) × (Fin m → (𝒳 × 𝒴) × 𝒴) ↦
        Sum.elim (fun i ↦ ω.1 i)
          (fun l ↦ if l = j then (ω.2 j).1 else ((ω.2 l).1.1, (ω.2 l).2))
          (Sum.inl i)) ⁻¹' sets (Sum.inl i)) =
        ((fun f ↦ f i) ⁻¹' sets (Sum.inl i)) ×ˢ Set.univ := by ext ω; simp
    rw [this, show μ = (Measure.pi fun _ : Fin n ↦ P).prod (Measure.pi fun _ : Fin m ↦ Q_joint)
      from rfl, Measure.prod_prod, measure_univ, mul_one]
  have hm₂ (l : Fin m) :
      (Measure.pi fun _ : Fin m ↦ Q_joint) ((fun f ↦ g_test l (f l)) ⁻¹' sets (Sum.inr l)) =
        μ ((fun ω : (Fin n → 𝒳 × 𝒴) × (Fin m → (𝒳 × 𝒴) × 𝒴) ↦
          Sum.elim (fun i ↦ ω.1 i)
            (fun l ↦ if l = j then (ω.2 j).1 else ((ω.2 l).1.1, (ω.2 l).2))
            (Sum.inr l)) ⁻¹' sets (Sum.inr l)) := by
    have : ((fun ω : (Fin n → 𝒳 × 𝒴) × (Fin m → (𝒳 × 𝒴) × 𝒴) ↦
        Sum.elim (fun i ↦ ω.1 i)
          (fun l ↦ if l = j then (ω.2 j).1 else ((ω.2 l).1.1, (ω.2 l).2))
          (Sum.inr l)) ⁻¹' sets (Sum.inr l)) =
        Set.univ ×ˢ ((fun f ↦ g_test l (f l)) ⁻¹' sets (Sum.inr l)) := by
      ext ω; by_cases hlj : l = j <;> simp [g_test, hlj]
    rw [this, show μ = (Measure.pi fun _ : Fin n ↦ P).prod (Measure.pi fun _ : Fin m ↦ Q_joint)
      from rfl, Measure.prod_prod, measure_univ, one_mul]
  simp_rw [hm₁, hm₂]
  let g : Fin n ⊕ Fin m → ℝ≥0∞ := fun k ↦
    μ ((fun ω : (Fin n → 𝒳 × 𝒴) × (Fin m → (𝒳 × 𝒴) × 𝒴) ↦
      Sum.elim (fun i ↦ ω.1 i)
        (fun l ↦ if l = j then (ω.2 j).1 else ((ω.2 l).1.1, (ω.2 l).2)) k) ⁻¹' sets k)
  change (∏ i ∈ S₁, g (Sum.inl i)) * (∏ l ∈ S₂, g (Sum.inr l)) = ∏ k ∈ S, g k
  rw [← Fintype.prod_ite_mem S₁ (fun i ↦ g (Sum.inl i)),
    ← Fintype.prod_ite_mem S₂ (fun l ↦ g (Sum.inr l))]
  dsimp only [S₁, S₂]
  simp_rw [Finset.mem_preimage]
  rw [← Fintype.prod_sum_type (fun k ↦ if k ∈ S then g k else 1), Fintype.prod_ite_mem S g]

private lemma iIndepFun_comp_fst_prod {Ω₁ Ω₂ ι α : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] [MeasurableSpace α]
    {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} [IsProbabilityMeasure μ₂]
    {F : ι → Ω₁ → α} (hF : iIndepFun F μ₁) :
    iIndepFun (fun k (ω : Ω₁ × Ω₂) ↦ F k ω.1) (μ₁.prod μ₂) := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets hsets
  have h1 : (⋂ k ∈ S, (fun ω : Ω₁ × Ω₂ ↦ F k ω.1) ⁻¹' sets k) =
      (⋂ k ∈ S, (F k) ⁻¹' sets k) ×ˢ Set.univ := by ext ω; simp
  have h2 (k : ι) : ((fun ω : Ω₁ × Ω₂ ↦ F k ω.1) ⁻¹' sets k) = (F k ⁻¹' sets k) ×ˢ Set.univ := by
    ext ω; simp
  rw [h1, Measure.prod_prod, measure_univ, mul_one,
    (iIndepFun_iff_measure_inter_preimage_eq_mul.mp hF) S hsets]
  exact Finset.prod_congr rfl fun k _ ↦ by rw [h2 k, Measure.prod_prod, measure_univ, mul_one]

private lemma iIndepFun_comp_snd_prod {Ω₁ Ω₂ ι α : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] [MeasurableSpace α]
    {μ₁ : Measure Ω₁} [IsProbabilityMeasure μ₁] {μ₂ : Measure Ω₂} [IsProbabilityMeasure μ₂]
    {F : ι → Ω₂ → α} (hF : iIndepFun F μ₂) :
    iIndepFun (fun k (ω : Ω₁ × Ω₂) ↦ F k ω.2) (μ₁.prod μ₂) := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets hsets
  have h1 : (⋂ k ∈ S, (fun ω : Ω₁ × Ω₂ ↦ F k ω.2) ⁻¹' sets k) =
      Set.univ ×ˢ (⋂ k ∈ S, (F k) ⁻¹' sets k) := by ext ω; simp
  have h2 (k : ι) : ((fun ω : Ω₁ × Ω₂ ↦ F k ω.2) ⁻¹' sets k) = Set.univ ×ˢ (F k ⁻¹' sets k) := by
    ext ω; simp
  rw [h1, Measure.prod_prod, measure_univ, one_mul,
    (iIndepFun_iff_measure_inter_preimage_eq_mul.mp hF) S hsets]
  exact Finset.prod_congr rfl fun k _ ↦ by rw [h2 k, Measure.prod_prod, measure_univ, one_mul]

private lemma map_prod_fst_comp {Ω₁ Ω₂ α : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] [MeasurableSpace α]
    (μ₁ : Measure Ω₁) (μ₂ : Measure Ω₂) [IsProbabilityMeasure μ₂]
    {g : Ω₁ → α} (hg : Measurable g) :
    (μ₁.prod μ₂).map (fun ω ↦ g ω.1) = μ₁.map g := by
  calc
    (μ₁.prod μ₂).map (fun ω ↦ g ω.1) = ((μ₁.prod μ₂).map Prod.fst).map g :=
      (Measure.map_map hg measurable_fst).symm
    _ = μ₁.map g := by rw [Measure.map_fst_prod, measure_univ, one_smul]

private lemma map_prod_snd_comp {Ω₁ Ω₂ α : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] [MeasurableSpace α]
    (μ₁ : Measure Ω₁) [IsProbabilityMeasure μ₁] (μ₂ : Measure Ω₂) [SFinite μ₂]
    {g : Ω₂ → α} (hg : Measurable g) :
    (μ₁.prod μ₂).map (fun ω ↦ g ω.2) = μ₂.map g := by
  calc
    (μ₁.prod μ₂).map (fun ω ↦ g ω.2) = ((μ₁.prod μ₂).map Prod.snd).map g :=
      (Measure.map_map hg measurable_snd).symm
    _ = μ₂.map g := by rw [Measure.map_snd_prod, measure_univ, one_smul]

private lemma map_ite_cal {𝒳 𝒴 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    {n m : ℕ} (P : Measure (𝒳 × 𝒴)) (Q_joint : Measure ((𝒳 × 𝒴) × 𝒴))
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q_joint] (i : Fin n) :
    ((Measure.pi fun _ : Fin n ↦ P).prod (Measure.pi fun _ : Fin m ↦ Q_joint)).map
      (fun ω ↦ ω.1 i) = P :=
  (map_prod_fst_comp _ _ (measurable_pi_apply i)).trans
    (measurePreserving_eval (fun _ : Fin n ↦ P) i).map_eq

private lemma map_ite_test {𝒳 𝒴 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    {n m : ℕ} (P : Measure (𝒳 × 𝒴)) (Q_joint : Measure ((𝒳 × 𝒴) × 𝒴))
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q_joint] (j : Fin m) :
    ((Measure.pi fun _ : Fin n ↦ P).prod (Measure.pi fun _ : Fin m ↦ Q_joint)).map
      (fun ω ↦ (ω.2 j).1) = Q_joint.map Prod.fst :=
  (map_prod_snd_comp _ _ (measurable_fst.comp (measurable_pi_apply j))).trans
    ((Measure.map_map measurable_fst (measurable_pi_apply j)).symm.trans
      (congrArg (Measure.map Prod.fst)
        (measurePreserving_eval (fun _ : Fin m ↦ Q_joint) j).map_eq))

private lemma unitIntervalMeasure_real_Iic_le (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    unitIntervalMeasure.real (Set.Iic u) ≤ u := by
  have h_inter : Set.Iic u ∩ Set.Icc (0 : ℝ) 1 = Set.Icc (0 : ℝ) (min 1 u) := by
    ext x; simp [le_min_iff, and_comm, and_left_comm]
  rw [Measure.real, unitIntervalMeasure_def, Measure.restrict_apply measurableSet_Iic,
    h_inter, Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal (le_min zero_le_one hu.1)]
  exact min_le_right 1 u

private lemma ite_pop_measures_prob {𝒳 𝒴 Ω : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    [MeasurableSpace Ω] {μ_pop : Measure Ω} [IsProbabilityMeasure μ_pop]
    {X : Ω → 𝒳} {O : Bool → Ω → 𝒴} {A : Ω → Bool}
    (hX : Measurable X) (hO₀ : Measurable (O false)) (hO₁ : Measurable (O true)) (hA : Measurable A)
    (hπ_pos : 0 < μ_pop {ω | A ω = true}) (hπ_lt : μ_pop {ω | A ω = true} < 1) :
    IsProbabilityMeasure ((μ_pop[|{ω | A ω = true}]).map (fun ω ↦ (X ω, O true ω))) ∧
      IsProbabilityMeasure
        ((μ_pop[|{ω | A ω = false}]).map (fun ω ↦ ((X ω, O true ω), O false ω))) ∧
      ((μ_pop[|{ω | A ω = false}]).map (fun ω ↦ ((X ω, O true ω), O false ω))).map Prod.fst =
        (μ_pop[|{ω | A ω = false}]).map (fun ω ↦ (X ω, O true ω)) := by
  obtain ⟨hS₁_ne, hS₀_ne⟩ := measure_cond_true_false_pos hA hπ_pos hπ_lt
  have _ : IsProbabilityMeasure (μ_pop[|{ω | A ω = true}]) := cond_isProbabilityMeasure hS₁_ne
  have _ : IsProbabilityMeasure (μ_pop[|{ω | A ω = false}]) := cond_isProbabilityMeasure hS₀_ne
  have hXO : Measurable fun ω ↦ (X ω, O true ω) := hX.prodMk hO₁
  have hXO₀ : Measurable fun ω ↦ ((X ω, O true ω), O false ω) := hXO.prodMk hO₀
  refine ⟨(Measure.isProbabilityMeasure_map_iff hXO.aemeasurable).mpr inferInstance,
    (Measure.isProbabilityMeasure_map_iff hXO₀.aemeasurable).mpr inferInstance, ?_⟩
  rw [Measure.map_map measurable_fst hXO₀]
  rfl

private lemma iIndepFun_comp_measurePreserving {Ω₁ Ω₂ ι : Type*} {β : ι → Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] [(i : ι) → MeasurableSpace (β i)]
    {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} {f : Ω₁ → Ω₂} {F : (i : ι) → Ω₂ → β i}
    (hf : Measurable f) (hmap : μ₁.map f = μ₂) (hF_meas : ∀ i, Measurable (F i))
    (hF : iIndepFun F μ₂) :
    iIndepFun (fun i ω ↦ F i (f ω)) μ₁ := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at hF ⊢
  intro S sets hsets
  have hm (i : ι) (hi : i ∈ S) : MeasurableSet (F i ⁻¹' sets i) :=
    (hF_meas i) (hsets i hi)
  have h1 : (⋂ i ∈ S, (fun ω ↦ F i (f ω)) ⁻¹' sets i) =
      f ⁻¹' (⋂ i ∈ S, F i ⁻¹' sets i) := by ext ω; simp
  rw [h1, ← Measure.map_apply hf (Finset.measurableSet_biInter S hm), hmap, hF S hsets]
  exact Finset.prod_congr rfl fun i hi ↦ by
    rw [← hmap, Measure.map_apply hf (hm i hi)]
    rfl

private lemma measurePreserving_prodProdProdComm_ite {α β γ δ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace δ]
    (μa : Measure α) (μb : Measure β) (μc : Measure γ) (μd : Measure δ)
    [IsProbabilityMeasure μa] [IsProbabilityMeasure μb]
    [IsProbabilityMeasure μc] [IsProbabilityMeasure μd] :
    MeasurePreserving (fun p : (α × β) × (γ × δ) ↦ ((p.1.1, p.2.1), (p.1.2, p.2.2)))
      ((μa.prod μb).prod (μc.prod μd)) ((μa.prod μc).prod (μb.prod μd)) := by
  have h := (MeasureTheory.measurePreserving_prodAssoc μa μc (μb.prod μd)).symm.comp
    (((MeasurePreserving.id μa).prod (MeasureTheory.measurePreserving_prodAssoc μc μb μd)).comp
      (((MeasurePreserving.id μa).prod ((⟨measurable_swap, Measure.prod_swap⟩ :
        MeasurePreserving Prod.swap (μb.prod μc) (μc.prod μb)).prod
          (MeasurePreserving.id μd))).comp
        (((MeasurePreserving.id μa).prod
          (MeasureTheory.measurePreserving_prodAssoc μb μc μd).symm).comp
          (MeasureTheory.measurePreserving_prodAssoc μa μb (μc.prod μd)))))
  convert h using 1
  funext ⟨⟨a, b⟩, ⟨c, d⟩⟩; rfl

private lemma measurePreserving_pi_prod {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ₁ : Measure α) (μ₂ : Measure β) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] :
    ∀ m : ℕ, MeasurePreserving (fun (f : Fin m → α × β) ↦ (fun l ↦ (f l).1, fun l ↦ (f l).2))
      (Measure.pi fun _ : Fin m ↦ μ₁.prod μ₂)
      ((Measure.pi fun _ : Fin m ↦ μ₁).prod (Measure.pi fun _ : Fin m ↦ μ₂))
  | 0 => by
    have hm : Measurable (fun (f : Fin 0 → α × β) ↦ (fun l ↦ (f l).1, fun l ↦ (f l).2)) :=
      (measurable_pi_iff.mpr fun l ↦ Fin.elim0 l).prodMk
        (measurable_pi_iff.mpr fun l ↦ Fin.elim0 l)
    refine ⟨hm, Measure.ext fun s _ ↦ ?_⟩
    rcases Set.eq_empty_or_nonempty s with rfl | ⟨x, hx⟩
    · simp
    · have hs : s = Set.univ := Set.eq_univ_of_forall fun y ↦ Subsingleton.elim y x ▸ hx
      rw [hs, Measure.map_apply hm MeasurableSet.univ, Set.preimage_univ, measure_univ,
        measure_univ]
  | m + 1 => by
    have h_comp := (((measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ μ₁) 0).symm.prod
      (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ μ₂) 0).symm).comp
        (measurePreserving_prodProdProdComm_ite μ₁ μ₂
          (Measure.pi fun _ : Fin m ↦ μ₁) (Measure.pi fun _ : Fin m ↦ μ₂))).comp
      (((MeasurePreserving.id (μ₁.prod μ₂)).prod (measurePreserving_pi_prod μ₁ μ₂ m)).comp
        (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ μ₁.prod μ₂) 0))
    convert h_comp using 1
    funext f
    ext l <;> cases l using Fin.cases <;> simp <;> rfl

end ProductIndependence

section RandomizedExperiments

variable {𝒳 𝒴 Ω_pop : Type*}

/-- **Corollary 5.1 (`\label{cor:ite_randomized}`, randomized unweighted BH, `ite.tex:84-86`)**:
in a completely randomized experiment, running Benjamini--Hochberg at level `q ≥ 0` on randomized
unweighted conformal p-values (`unweightedConformalPVal V`) controls the ITE selective FDR at `≤ q`
via Theorem A.2 (`bhWeightedFDR` at `w ≡ 1`). -/
theorem ite_randomized_bh_fdr_le [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [Preorder 𝒴]
    [MeasurableSpace Ω_pop] {n m : ℕ} {μ_pop : Measure Ω_pop} [IsProbabilityMeasure μ_pop]
    {X : Ω_pop → 𝒳} {O : Bool → Ω_pop → 𝒴} {A : Ω_pop → Bool}
    (hX : Measurable X) (hO₀ : Measurable (O false)) (hO₁ : Measurable (O true)) (hA : Measurable A)
    (hπ_pos : 0 < μ_pop {ω | A ω = true}) (hπ_lt : μ_pop {ω | A ω = true} < 1)
    (hind : IndepFun A (fun ω ↦ (X ω, O true ω)) μ_pop)
    (hY_le : MeasurableSet {p : 𝒴 × 𝒴 | p.1 ≤ p.2})
    {V : 𝒳 → 𝒴 → ℝ} (hV_mono : IsMonotoneScore V) (hV_meas : Measurable (Function.uncurry V))
    {q : ℝ} (hq : 0 ≤ q) :
    let P := (μ_pop[|{ω | A ω = true}]).map (fun ω ↦ (X ω, O true ω))
    let Q_joint := (μ_pop[|{ω | A ω = false}]).map (fun ω ↦ ((X ω, O true ω), O false ω))
    let μ := (Measure.pi fun _ : Fin n ↦ P).prod
      (Measure.pi fun _ : Fin m ↦ Q_joint.prod unitIntervalMeasure)
    let p_nw (ω : (Fin n → 𝒳 × 𝒴) × (Fin m → ((𝒳 × 𝒴) × 𝒴) × ℝ)) (l : Fin m) : ℝ :=
      unweightedConformalPVal V ω.1 (ω.2 l).1.1.1 (ω.2 l).1.2 (ω.2 l).2
    let R (ω : (Fin n → 𝒳 × 𝒴) × (Fin m → ((𝒳 × 𝒴) × 𝒴) × ℝ)) : Finset (Fin m) :=
      bhRejectionSet q (p_nw ω)
    ∫ ω, wcsEmpiricalFDP (R ω) (fun j ↦ (ω.2 j).1.1.2 ≤ (ω.2 j).1.2) ∂μ ≤ q := by
  classical
  intro P Q_joint μ p_nw R
  obtain ⟨hP_prob, hQj_prob, hQ_eq⟩ := ite_pop_measures_prob hX hO₀ hO₁ hA hπ_pos hπ_lt
  have ⟨_, h_cov⟩ := iteCovariateShift_of_indepFun hX hO₁ hA hπ_pos hπ_lt hind
  have _ := h_cov.isProbabilityMeasure_right
  have _ := hP_prob
  have _ := hQj_prob
  let Ω := (Fin n → 𝒳 × 𝒴) × (Fin m → ((𝒳 × 𝒴) × 𝒴) × ℝ)
  let Z_cal : Ω → Fin n → 𝒳 × 𝒴 := fun ω ↦ ω.1
  let Z_test : Ω → Fin m → 𝒳 × 𝒴 := fun ω l ↦ (ω.2 l).1.1
  let c_test : Ω → Fin m → 𝒴 := fun ω l ↦ (ω.2 l).1.2
  let U : Ω → Fin m → ℝ := fun ω l ↦ (ω.2 l).2
  have hZ_test : Measurable Z_test := measurable_pi_iff.mpr fun l ↦
    measurable_fst.comp (measurable_fst.comp ((measurable_pi_apply l).comp measurable_snd))
  have hc_test : Measurable c_test := measurable_pi_iff.mpr fun l ↦
    measurable_snd.comp (measurable_fst.comp ((measurable_pi_apply l).comp measurable_snd))
  have hU_meas : Measurable U := measurable_pi_iff.mpr fun l ↦
    measurable_snd.comp ((measurable_pi_apply l).comp measurable_snd)
  have hZ_cal_law (i : Fin n) : μ.map (fun ω ↦ Z_cal ω i) = P :=
    (map_prod_fst_comp _ _ (measurable_pi_apply i)).trans
      (measurePreserving_eval (fun _ : Fin n ↦ P) i).map_eq
  have hZ_test_law (j : Fin m) : μ.map (fun ω ↦ Z_test ω j) =
      (μ_pop[|{ω | A ω = false}]).map (fun ω ↦ (X ω, O true ω)) := by
    have h1 : Measurable fun ω : Ω ↦ (ω.2 j).1 :=
      measurable_fst.comp ((measurable_pi_apply j).comp measurable_snd)
    have h2 : Measurable fun ω : Ω ↦ ω.2 j := (measurable_pi_apply j).comp measurable_snd
    rw [show (fun ω : Ω ↦ Z_test ω j) = Prod.fst ∘ (fun ω ↦ (ω.2 j).1) from rfl,
      ← Measure.map_map measurable_fst h1,
      show (fun ω : Ω ↦ (ω.2 j).1) = Prod.fst ∘ (fun ω ↦ ω.2 j) from rfl,
      ← Measure.map_map measurable_fst h2, map_prod_snd_comp _ _ (measurable_pi_apply j),
      (measurePreserving_eval (fun _ : Fin m ↦ Q_joint.prod unitIntervalMeasure) j).map_eq,
      Measure.map_fst_prod, measure_univ, one_smul, hQ_eq]
  have hU_law (j : Fin m) : μ.map (fun ω ↦ U ω j) = unitIntervalMeasure := by
    have h2 : Measurable fun ω : Ω ↦ ω.2 j := (measurable_pi_apply j).comp measurable_snd
    rw [show (fun ω : Ω ↦ U ω j) = Prod.snd ∘ (fun ω ↦ ω.2 j) from rfl,
      ← Measure.map_map measurable_snd h2, map_prod_snd_comp _ _ (measurable_pi_apply j),
      (measurePreserving_eval (fun _ : Fin m ↦ Q_joint.prod unitIntervalMeasure) j).map_eq,
      Measure.map_snd_prod, measure_univ, one_smul]
  let μ_data := (Measure.pi fun _ : Fin n ↦ P).prod (Measure.pi fun _ : Fin m ↦ Q_joint)
  let μ_U := Measure.pi fun _ : Fin m ↦ unitIntervalMeasure
  let φ : Ω → ((Fin n → 𝒳 × 𝒴) × (Fin m → (𝒳 × 𝒴) × 𝒴)) × (Fin m → ℝ) :=
    fun ω ↦ ((ω.1, fun l ↦ (ω.2 l).1), fun l ↦ (ω.2 l).2)
  have hφ : MeasurePreserving φ μ (μ_data.prod μ_U) :=
    (MeasureTheory.measurePreserving_prodAssoc (Measure.pi fun _ : Fin n ↦ P)
      (Measure.pi fun _ : Fin m ↦ Q_joint) μ_U).symm.comp
      ((MeasurePreserving.id (Measure.pi fun _ : Fin n ↦ P)).prod
        (measurePreserving_pi_prod Q_joint unitIntervalMeasure m))
  have hπ_data_meas : Measurable (fun ω : Ω ↦ (ω.1, fun l ↦ (ω.2 l).1)) :=
    measurable_fst.comp hφ.measurable
  have hπ_data_map : μ.map (fun ω : Ω ↦ (ω.1, fun l ↦ (ω.2 l).1)) = μ_data := by
    rw [show (fun ω : Ω ↦ (ω.1, fun l ↦ (ω.2 l).1)) = Prod.fst ∘ φ from rfl,
      ← Measure.map_map measurable_fst hφ.measurable, hφ.map_eq,
      Measure.map_fst_prod, measure_univ, one_smul]
  have hU_map : μ.map U = μ_U := by
    rw [show U = Prod.snd ∘ φ from rfl,
      ← Measure.map_map measurable_snd hφ.measurable, hφ.map_eq,
      Measure.map_snd_prod, measure_univ, one_smul]
  have hU_iid : iIndepFun (fun j ω ↦ U ω j) μ := by
    refine (iIndepFun_iff_map_fun_eq_pi_map fun j ↦
      ((measurable_pi_apply j).comp hU_meas).aemeasurable).mpr ?_
    change μ.map U = Measure.pi fun j : Fin m ↦ μ.map fun ω ↦ U ω j
    rw [hU_map]; exact congrArg Measure.pi (funext fun j ↦ (hU_law j).symm)
  have hU_indep_data : IndepFun U (fun ω ↦ (Z_cal ω, Z_test ω, c_test ω)) μ := by
    have h_pair_map : μ.map (fun ω ↦ (U ω, (ω.1, fun l ↦ (ω.2 l).1))) = μ_U.prod μ_data := by
      rw [show (fun ω : Ω ↦ (U ω, (ω.1, fun l ↦ (ω.2 l).1))) = Prod.swap ∘ φ from rfl,
        ← Measure.map_map measurable_swap hφ.measurable, hφ.map_eq, Measure.prod_swap]
    have h_ind_raw : IndepFun U (fun ω ↦ (ω.1, fun l ↦ (ω.2 l).1)) μ :=
      (indepFun_iff_map_prod_eq_prod_map_map hU_meas.aemeasurable hπ_data_meas.aemeasurable).mpr
        (by rw [h_pair_map, hU_map, hπ_data_map])
    exact h_ind_raw.comp measurable_id (measurable_fst.prodMk
      ((measurable_pi_iff.mpr fun l ↦ measurable_fst.comp ((measurable_pi_apply l).comp
        measurable_snd)).prodMk
      (measurable_pi_iff.mpr fun l ↦ measurable_snd.comp ((measurable_pi_apply l).comp
        measurable_snd))))
  have h_indep (j : Fin m) : iIndepFun (fun (k : Fin n ⊕ Fin m) ω ↦
      Sum.elim (fun i ↦ Z_cal ω i)
        (fun l ↦ if l = j then Z_test ω j else ((Z_test ω l).1, c_test ω l)) k) μ := by
    let F : Fin n ⊕ Fin m → (Fin n → 𝒳 × 𝒴) × (Fin m → (𝒳 × 𝒴) × 𝒴) → 𝒳 × 𝒴 := fun k d ↦
      Sum.elim (fun i ↦ d.1 i) (fun l ↦ if l = j then (d.2 j).1 else ((d.2 l).1.1, (d.2 l).2)) k
    have hF_meas (k : Fin n ⊕ Fin m) : Measurable (F k) := by
      cases k with
      | inl i => exact (measurable_pi_apply i).comp measurable_fst
      | inr l =>
        by_cases hlj : l = j
        · simp only [F, hlj, Sum.elim_inr, ↓reduceIte]
          exact measurable_fst.comp ((measurable_pi_apply j).comp measurable_snd)
        · simp only [F, hlj, Sum.elim_inr, ↓reduceIte]
          exact (measurable_fst.comp (measurable_fst.comp ((measurable_pi_apply l).comp
            measurable_snd))).prodMk (measurable_snd.comp ((measurable_pi_apply l).comp
            measurable_snd))
    exact iIndepFun_comp_measurePreserving hπ_data_meas hπ_data_map hF_meas
      (iIndepFun_ite_sample j)
  have h_bh := bhWeightedFDR h_cov hY_le hV_mono hV_meas hq
    measurable_fst hZ_test hc_test hZ_cal_law hZ_test_law h_indep
    hU_meas hU_law hU_indep_data hU_iid
  have h_rhs :
      ∫ p : (Fin n → 𝒳 × 𝒴) × (𝒳 × 𝒴),
        ((n : ℝ) + 1) / ((∑ _ : Fin n, (1 : ℝ)) + 1)
        ∂((Measure.pi fun _ : Fin n ↦ P).prod
          ((μ_pop[|{ω | A ω = false}]).map (fun ω ↦ (X ω, O true ω)))) = 1 := by
    have h_const :
        (fun _ : (Fin n → 𝒳 × 𝒴) × (𝒳 × 𝒴) ↦ ((n : ℝ) + 1) / ((∑ _ : Fin n, (1 : ℝ)) + 1)) =
          fun _ ↦ (1 : ℝ) := by
      ext
      rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one,
        div_self (by positivity : (n : ℝ) + 1 ≠ 0)]
    rw [h_const, integral_const, probReal_univ, smul_eq_mul, mul_one]
  have h_lhs :
      (∫ ω, wcsEmpiricalFDP (R ω) (fun j ↦ (ω.2 j).1.1.2 ≤ (ω.2 j).1.2) ∂μ) =
      ∫ ω, weightedSelectiveFDP (fun _ : Fin m ↦ (1 : ℝ)) (R ω)
        (@Finset.filter (Fin m) (fun j ↦ (ω.2 j).1.1.2 ≤ (ω.2 j).1.2)
          (Classical.decPred _) Finset.univ) ∂μ := by
    refine integral_congr_ae (ae_of_all μ fun ω ↦ ?_)
    dsimp only
    rw [wcsEmpiricalFDP_def, weightedSelectiveFDP_def]
    have hfilt :
        @Finset.filter (Fin m) (fun j ↦ (ω.2 j).1.1.2 ≤ (ω.2 j).1.2)
          (Classical.decPred _) (R ω) =
        R ω ∩ @Finset.filter (Fin m) (fun j ↦ (ω.2 j).1.1.2 ≤ (ω.2 j).1.2)
          (Classical.decPred _) Finset.univ := by ext j; simp
    simp only [inv_one, Finset.sum_const, nsmul_eq_mul, mul_one, hfilt]
  rw [h_lhs]
  exact h_bh.trans_eq (by rw [h_rhs, mul_one])

/-- **Corollary 5.1 (Algorithm 1 variant, `ite.tex:84-86`)**: under complete randomization,
Algorithm 1 with `w ≡ 1` and tie-inclusive conformal p-values controls ITE selective FDR `≤ q`. -/
theorem ite_randomized_wcsTieDtm_fdr_le [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [Preorder 𝒴]
    [MeasurableSpace Ω_pop] {n m : ℕ} {μ_pop : Measure Ω_pop} [IsProbabilityMeasure μ_pop]
    {X : Ω_pop → 𝒳} {O : Bool → Ω_pop → 𝒴} {A : Ω_pop → Bool}
    (hX : Measurable X) (hO₀ : Measurable (O false)) (hO₁ : Measurable (O true)) (hA : Measurable A)
    (hπ_pos : 0 < μ_pop {ω | A ω = true}) (hπ_lt : μ_pop {ω | A ω = true} < 1)
    (hind : IndepFun A (fun ω ↦ (X ω, O true ω)) μ_pop)
    (hY_le : MeasurableSet {p : 𝒴 × 𝒴 | p.1 ≤ p.2})
    {V : 𝒳 → 𝒴 → ℝ} (hV_mono : IsMonotoneScore V) (hV_meas : Measurable (Function.uncurry V))
    {q : ℝ} (hq : 0 ≤ q) :
    let P := (μ_pop[|{ω | A ω = true}]).map (fun ω ↦ (X ω, O true ω))
    let Q_joint := (μ_pop[|{ω | A ω = false}]).map (fun ω ↦ ((X ω, O true ω), O false ω))
    let μ := (Measure.pi fun _ : Fin n ↦ P).prod (Measure.pi fun _ : Fin m ↦ Q_joint)
    ∫ ω, wcsEmpiricalFDP
      (wcsAlgTieDtmSet q (fun _ ↦ (1 : ℝ)) V ω.1 (fun l ↦ (ω.2 l).1.1) (fun l ↦ (ω.2 l).2))
      (fun j ↦ (ω.2 j).1.2 ≤ (ω.2 j).2) ∂μ ≤ q := by
  intro P Q_joint μ
  obtain ⟨hP_prob, hQj_prob, hQ_eq⟩ := ite_pop_measures_prob hX hO₀ hO₁ hA hπ_pos hπ_lt
  have ⟨_, h_cov⟩ := iteCovariateShift_of_indepFun hX hO₁ hA hπ_pos hπ_lt hind
  exact wcsAlgTieDtmSet_fdr_le h_cov hV_mono hV_meas hq
    measurable_fst
    (measurable_pi_iff.mpr fun l ↦ measurable_fst.comp ((measurable_pi_apply l).comp
      measurable_snd))
    (measurable_pi_iff.mpr fun l ↦ measurable_snd.comp ((measurable_pi_apply l).comp
      measurable_snd))
    hY_le (map_ite_cal P Q_joint) (fun j ↦ (map_ite_test P Q_joint j).trans hQ_eq)
    (fun j ↦ iIndepFun_ite_sample j)

end RandomizedExperiments

section ObservationalKnownAndEstimatedWeights

variable {𝒳 𝒴 Ω_pop Ω_est : Type*}

private lemma ite_prop_weight_scale_eq (π c : ℝ) (hc : 0 < c) (hπ0 : 0 < π) (hπ1 : π < 1)
    (e : 𝒳 → ℝ) :
    (π / ((1 - π) * c)) ≠ 0 ∧
      (fun x ↦ (π / ((1 - π) * c)) * (c * ((1 - e x) / e x))) = iteWeight π e := by
  have h1π : 0 < 1 - π := sub_pos.mpr hπ1
  refine ⟨by positivity, funext fun x ↦ ?_⟩
  rw [iteWeight_def]
  field_simp [hc.ne', h1π.ne']

private lemma ite_weight_setup_aux [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    [MeasurableSpace Ω_pop] [StandardBorelSpace Ω_pop]
    {μ_pop : Measure Ω_pop} [IsProbabilityMeasure μ_pop]
    {X : Ω_pop → 𝒳} {O : Bool → Ω_pop → 𝒴} {A : Ω_pop → Bool}
    (hX : Measurable X) (hO₀ : Measurable (O false)) (hO₁ : Measurable (O true)) (hA : Measurable A)
    (hUnc : IsUnconfounded A (O false) (O true) (MeasurableSpace.comap X inferInstance)
      hX.comap_le μ_pop)
    {e : 𝒳 → ℝ} (he_meas : Measurable e) (he_bounds : ∀ x, 0 < e x ∧ e x < 1)
    (he_ae : (fun ω ↦ e (X ω)) =ᵐ[μ_pop]
      propensityScore A (MeasurableSpace.comap X inferInstance) μ_pop)
    (hπ_pos : 0 < μ_pop {ω | A ω = true}) (hπ_lt : μ_pop {ω | A ω = true} < 1)
    {c : ℝ} (hc_pos : 0 < c) :
    let π := μ_pop.real {ω | A ω = true}
    let P := (μ_pop[|{ω | A ω = true}]).map (fun ω ↦ (X ω, O true ω))
    let Q := (μ_pop[|{ω | A ω = false}]).map (fun ω ↦ (X ω, O true ω))
    let Q_joint := (μ_pop[|{ω | A ω = false}]).map (fun ω ↦ ((X ω, O true ω), O false ω))
    IsProbabilityMeasure P ∧ IsProbabilityMeasure Q_joint ∧ Q_joint.map Prod.fst = Q ∧
      IsCovariateShift P Q (iteWeight π e) ∧
      (π / ((1 - π) * c)) ≠ 0 ∧
      (fun x ↦ (π / ((1 - π) * c)) * (c * ((1 - e x) / e x))) = iteWeight π e := by
  obtain ⟨hP, hQj, hQ⟩ := ite_pop_measures_prob hX hO₀ hO₁ hA hπ_pos hπ_lt
  obtain ⟨hπ0, hπ1⟩ := real_true_lt_one hA hπ_pos hπ_lt
  have hcov := iteCovariateShift_of_isUnconfounded hX hO₀ hO₁ hA hUnc he_meas he_bounds he_ae
    hπ_pos hπ_lt
  obtain ⟨hk, hw⟩ := ite_prop_weight_scale_eq (μ_pop.real {ω | A ω = true}) c hc_pos hπ0 hπ1 e
  exact ⟨hP, hQj, hQ, hcov, hk, hw⟩

/-- **Corollary 5.3 (`\label{cor:ite_weight}`, deterministic pruning, `ite.tex:131-140`)**:
under strong ignorability (`IsUnconfounded`), Algorithm 1 run with any proportional propensity
weight `w_prop x = c * ((1 - e x) / e x)` (`0 < c`) controls ITE selective FDR `≤ q`. -/
theorem ite_weight_tieDtm_fdr_le [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [Preorder 𝒴]
    [MeasurableSpace Ω_pop] [StandardBorelSpace Ω_pop] {n m : ℕ}
    {μ_pop : Measure Ω_pop} [IsProbabilityMeasure μ_pop]
    {X : Ω_pop → 𝒳} {O : Bool → Ω_pop → 𝒴} {A : Ω_pop → Bool}
    (hX : Measurable X) (hO₀ : Measurable (O false)) (hO₁ : Measurable (O true)) (hA : Measurable A)
    (hUnc : IsUnconfounded A (O false) (O true) (MeasurableSpace.comap X inferInstance)
      hX.comap_le μ_pop)
    {e : 𝒳 → ℝ} (he_meas : Measurable e) (he_bounds : ∀ x, 0 < e x ∧ e x < 1)
    (he_ae : (fun ω ↦ e (X ω)) =ᵐ[μ_pop]
      propensityScore A (MeasurableSpace.comap X inferInstance) μ_pop)
    (hπ_pos : 0 < μ_pop {ω | A ω = true}) (hπ_lt : μ_pop {ω | A ω = true} < 1)
    {c : ℝ} (hc_pos : 0 < c)
    (hY_le : MeasurableSet {p : 𝒴 × 𝒴 | p.1 ≤ p.2})
    {V : 𝒳 → 𝒴 → ℝ} (hV_mono : IsMonotoneScore V) (hV_meas : Measurable (Function.uncurry V))
    {q : ℝ} (hq : 0 ≤ q) :
    let P := (μ_pop[|{ω | A ω = true}]).map (fun ω ↦ (X ω, O true ω))
    let Q_joint := (μ_pop[|{ω | A ω = false}]).map (fun ω ↦ ((X ω, O true ω), O false ω))
    let μ := (Measure.pi fun _ : Fin n ↦ P).prod (Measure.pi fun _ : Fin m ↦ Q_joint)
    let w_prop : 𝒳 → ℝ := fun x ↦ c * ((1 - e x) / e x)
    ∫ ω, wcsEmpiricalFDP
      (wcsAlgTieDtmSet q w_prop V ω.1 (fun l ↦ (ω.2 l).1.1) (fun l ↦ (ω.2 l).2))
      (fun j ↦ (ω.2 j).1.2 ≤ (ω.2 j).2) ∂μ ≤ q := by
  intro P Q_joint μ w_prop
  obtain ⟨hP_prob, hQj_prob, hQ_eq, h_cov, hκ_ne, h_w_eq⟩ :=
    ite_weight_setup_aux hX hO₀ hO₁ hA hUnc he_meas he_bounds he_ae hπ_pos hπ_lt hc_pos
  have h_set_eq (ω : (Fin n → 𝒳 × 𝒴) × (Fin m → (𝒳 × 𝒴) × 𝒴)) :
      wcsAlgTieDtmSet q w_prop V ω.1 (fun l ↦ (ω.2 l).1.1) (fun l ↦ (ω.2 l).2) =
        wcsAlgTieDtmSet q (iteWeight (μ_pop.real {ω | A ω = true}) e) V ω.1
          (fun l ↦ (ω.2 l).1.1) (fun l ↦ (ω.2 l).2) := by
    rw [← h_w_eq]; exact (wcsAlgTieDtmSet_const_mul hκ_ne _ _ _ _ _ _).symm
  simp_rw [h_set_eq]
  exact wcsAlgTieDtmSet_fdr_le h_cov hV_mono hV_meas hq
    measurable_fst
    (measurable_pi_iff.mpr fun l ↦ measurable_fst.comp ((measurable_pi_apply l).comp
      measurable_snd))
    (measurable_pi_iff.mpr fun l ↦ measurable_snd.comp ((measurable_pi_apply l).comp
      measurable_snd))
    hY_le (map_ite_cal P Q_joint) (fun j ↦ (map_ite_test P Q_joint j).trans hQ_eq)
    (fun j ↦ iIndepFun_ite_sample j)

private lemma measurable_iteDataExtract {𝒳 𝒴 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    {n m : ℕ} :
    Measurable (fun d : (Fin n → 𝒳 × 𝒴) × (Fin m → (𝒳 × 𝒴) × 𝒴) ↦
      (d.1, fun l ↦ (d.2 l).1, fun l ↦ (d.2 l).2)) :=
  measurable_fst.prodMk
    ((measurable_pi_iff.mpr fun l ↦ measurable_fst.comp ((measurable_pi_apply l).comp
      measurable_snd)).prodMk
    (measurable_pi_iff.mpr fun l ↦ measurable_snd.comp ((measurable_pi_apply l).comp
      measurable_snd)))

private lemma indepFun_ite_prod_left [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    [MeasurableSpace Ω_pop] {n m : ℕ}
    {μ_data : Measure ((Fin n → 𝒳 × 𝒴) × (Fin m → (𝒳 × 𝒴) × 𝒴))} [IsProbabilityMeasure μ_data]
    {μ₂ : Measure Ω_pop} [IsProbabilityMeasure μ₂] :
    IndepFun (fun ω : ((Fin n → 𝒳 × 𝒴) × (Fin m → (𝒳 × 𝒴) × 𝒴)) × Ω_pop ↦ ω.2)
      (fun ω ↦ (ω.1.1, fun l ↦ (ω.1.2 l).1, fun l ↦ (ω.1.2 l).2)) (μ_data.prod μ₂) :=
  (indepFun_prod measurable_id measurable_id).symm.comp measurable_id measurable_iteDataExtract

private lemma indepFun_ite_prod_right [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    [MeasurableSpace Ω_pop] {n m : ℕ} {μ₁ : Measure Ω_pop} [IsProbabilityMeasure μ₁]
    {μ_data : Measure ((Fin n → 𝒳 × 𝒴) × (Fin m → (𝒳 × 𝒴) × 𝒴))} [IsProbabilityMeasure μ_data] :
    IndepFun Prod.fst
      (fun ω : Ω_pop × (Fin n → 𝒳 × 𝒴) × (Fin m → (𝒳 × 𝒴) × 𝒴) ↦
        (ω.2.1, fun l ↦ (ω.2.2 l).1, fun l ↦ (ω.2.2 l).2))
      (μ₁.prod μ_data) :=
  (indepFun_prod measurable_id measurable_id).comp measurable_id measurable_iteDataExtract

/-- **Corollary 5.3 (`\label{cor:ite_weight}`, homogeneous pruning, `ite.tex:131-140`)**. -/
theorem ite_weight_tieHomo_fdr_le [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [Preorder 𝒴]
    [MeasurableSpace Ω_pop] [StandardBorelSpace Ω_pop] {n m : ℕ}
    {μ_pop : Measure Ω_pop} [IsProbabilityMeasure μ_pop]
    {X : Ω_pop → 𝒳} {O : Bool → Ω_pop → 𝒴} {A : Ω_pop → Bool}
    (hX : Measurable X) (hO₀ : Measurable (O false)) (hO₁ : Measurable (O true)) (hA : Measurable A)
    (hUnc : IsUnconfounded A (O false) (O true) (MeasurableSpace.comap X inferInstance)
      hX.comap_le μ_pop)
    {e : 𝒳 → ℝ} (he_meas : Measurable e) (he_bounds : ∀ x, 0 < e x ∧ e x < 1)
    (he_ae : (fun ω ↦ e (X ω)) =ᵐ[μ_pop]
      propensityScore A (MeasurableSpace.comap X inferInstance) μ_pop)
    (hπ_pos : 0 < μ_pop {ω | A ω = true}) (hπ_lt : μ_pop {ω | A ω = true} < 1)
    {c : ℝ} (hc_pos : 0 < c)
    (hY_le : MeasurableSet {p : 𝒴 × 𝒴 | p.1 ≤ p.2})
    {V : 𝒳 → 𝒴 → ℝ} (hV_mono : IsMonotoneScore V) (hV_meas : Measurable (Function.uncurry V))
    {q : ℝ} (hq : 0 ≤ q) :
    let P := (μ_pop[|{ω | A ω = true}]).map (fun ω ↦ (X ω, O true ω))
    let Q_joint := (μ_pop[|{ω | A ω = false}]).map (fun ω ↦ ((X ω, O true ω), O false ω))
    let μ := ((Measure.pi fun _ : Fin n ↦ P).prod (Measure.pi fun _ : Fin m ↦ Q_joint)).prod
      unitIntervalMeasure
    let w_prop : 𝒳 → ℝ := fun x ↦ c * ((1 - e x) / e x)
    ∫ ω, wcsEmpiricalFDP
      (wcsAlgTieHomoSet q w_prop V ω.1.1 (fun l ↦ (ω.1.2 l).1.1) (fun l ↦ (ω.1.2 l).2) ω.2)
      (fun j ↦ (ω.1.2 j).1.2 ≤ (ω.1.2 j).2) ∂μ ≤ q := by
  intro P Q_joint μ w_prop
  obtain ⟨hP_prob, hQj_prob, hQ_eq, h_cov, hκ_ne, h_w_eq⟩ :=
    ite_weight_setup_aux hX hO₀ hO₁ hA hUnc he_meas he_bounds he_ae hπ_pos hπ_lt hc_pos
  have h_set_eq (ω : ((Fin n → 𝒳 × 𝒴) × (Fin m → (𝒳 × 𝒴) × 𝒴)) × ℝ) :
      wcsAlgTieHomoSet q w_prop V ω.1.1 (fun l ↦ (ω.1.2 l).1.1) (fun l ↦ (ω.1.2 l).2) ω.2 =
        wcsAlgTieHomoSet q (iteWeight (μ_pop.real {ω | A ω = true}) e) V ω.1.1
          (fun l ↦ (ω.1.2 l).1.1) (fun l ↦ (ω.1.2 l).2) ω.2 := by
    rw [← h_w_eq]; exact (wcsAlgTieHomoSet_const_mul hκ_ne _ _ _ _ _ _ _).symm
  simp_rw [h_set_eq]
  have h_unif : ∀ u ∈ Set.Icc (0 : ℝ) 1, μ.real {ω | ω.2 ≤ u} ≤ u := by
    intro u hu
    have hpre : {ω : ((Fin n → 𝒳 × 𝒴) × (Fin m → (𝒳 × 𝒴) × 𝒴)) × ℝ | ω.2 ≤ u} =
        Set.univ ×ˢ Set.Iic u := by ext ω; simp
    rw [hpre, Measure.real, Measure.prod_prod, measure_univ, one_mul, ← Measure.real]
    exact unitIntervalMeasure_real_Iic_le u hu
  exact wcsAlgTieHomoSet_fdr_le h_cov hV_mono hV_meas hq
    (measurable_fst.comp measurable_fst)
    (measurable_pi_iff.mpr fun l ↦ measurable_fst.comp ((measurable_pi_apply l).comp
      (measurable_snd.comp measurable_fst)))
    (measurable_pi_iff.mpr fun l ↦ measurable_snd.comp ((measurable_pi_apply l).comp
      (measurable_snd.comp measurable_fst)))
    hY_le
    (fun i ↦ (map_prod_fst_comp _ _ ((measurable_pi_apply i).comp measurable_fst)).trans
      (map_ite_cal P Q_joint i))
    (fun j ↦ ((map_prod_fst_comp _ _
      (measurable_fst.comp ((measurable_pi_apply j).comp measurable_snd))).trans
        (map_ite_test P Q_joint j)).trans hQ_eq)
    (fun j ↦ iIndepFun_comp_fst_prod (iIndepFun_ite_sample j))
    measurable_snd h_unif indepFun_ite_prod_left

/-- **Corollary 5.3 (`\label{cor:ite_weight}`, heterogeneous pruning, `ite.tex:131-140`)**. -/
theorem ite_weight_tieHete_fdr_le [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [Preorder 𝒴]
    [MeasurableSpace Ω_pop] [StandardBorelSpace Ω_pop] {n m : ℕ}
    {μ_pop : Measure Ω_pop} [IsProbabilityMeasure μ_pop]
    {X : Ω_pop → 𝒳} {O : Bool → Ω_pop → 𝒴} {A : Ω_pop → Bool}
    (hX : Measurable X) (hO₀ : Measurable (O false)) (hO₁ : Measurable (O true)) (hA : Measurable A)
    (hUnc : IsUnconfounded A (O false) (O true) (MeasurableSpace.comap X inferInstance)
      hX.comap_le μ_pop)
    {e : 𝒳 → ℝ} (he_meas : Measurable e) (he_bounds : ∀ x, 0 < e x ∧ e x < 1)
    (he_ae : (fun ω ↦ e (X ω)) =ᵐ[μ_pop]
      propensityScore A (MeasurableSpace.comap X inferInstance) μ_pop)
    (hπ_pos : 0 < μ_pop {ω | A ω = true}) (hπ_lt : μ_pop {ω | A ω = true} < 1)
    {c : ℝ} (hc_pos : 0 < c)
    (hY_le : MeasurableSet {p : 𝒴 × 𝒴 | p.1 ≤ p.2})
    {V : 𝒳 → 𝒴 → ℝ} (hV_mono : IsMonotoneScore V) (hV_meas : Measurable (Function.uncurry V))
    {q : ℝ} (hq : 0 ≤ q) :
    let P := (μ_pop[|{ω | A ω = true}]).map (fun ω ↦ (X ω, O true ω))
    let Q_joint := (μ_pop[|{ω | A ω = false}]).map (fun ω ↦ ((X ω, O true ω), O false ω))
    let μ := ((Measure.pi fun _ : Fin n ↦ P).prod (Measure.pi fun _ : Fin m ↦ Q_joint)).prod
      (Measure.pi fun _ : Fin m ↦ unitIntervalMeasure)
    let w_prop : 𝒳 → ℝ := fun x ↦ c * ((1 - e x) / e x)
    ∫ ω, wcsEmpiricalFDP
      (wcsAlgTieHeteSet q w_prop V ω.1.1 (fun l ↦ (ω.1.2 l).1.1) (fun l ↦ (ω.1.2 l).2) ω.2)
      (fun j ↦ (ω.1.2 j).1.2 ≤ (ω.1.2 j).2) ∂μ ≤ q := by
  intro P Q_joint μ w_prop
  obtain ⟨hP_prob, hQj_prob, hQ_eq, h_cov, hκ_ne, h_w_eq⟩ :=
    ite_weight_setup_aux hX hO₀ hO₁ hA hUnc he_meas he_bounds he_ae hπ_pos hπ_lt hc_pos
  have h_set_eq (ω : ((Fin n → 𝒳 × 𝒴) × (Fin m → (𝒳 × 𝒴) × 𝒴)) × (Fin m → ℝ)) :
      wcsAlgTieHeteSet q w_prop V ω.1.1 (fun l ↦ (ω.1.2 l).1.1) (fun l ↦ (ω.1.2 l).2) ω.2 =
        wcsAlgTieHeteSet q (iteWeight (μ_pop.real {ω | A ω = true}) e) V ω.1.1
          (fun l ↦ (ω.1.2 l).1.1) (fun l ↦ (ω.1.2 l).2) ω.2 := by
    rw [← h_w_eq]; exact (wcsAlgTieHeteSet_const_mul hκ_ne _ _ _ _ _ _ _).symm
  simp_rw [h_set_eq]
  have h_unif : ∀ j : Fin m, ∀ u ∈ Set.Icc (0 : ℝ) 1, μ.real {ω | ω.2 j ≤ u} ≤ u := by
    intro j u hu
    have hpre : {ω : ((Fin n → 𝒳 × 𝒴) × (Fin m → (𝒳 × 𝒴) × 𝒴)) × (Fin m → ℝ) | ω.2 j ≤ u} =
        Set.univ ×ˢ ((fun f : Fin m → ℝ ↦ f j) ⁻¹' Set.Iic u) := by ext ω; simp
    rw [hpre, Measure.real, Measure.prod_prod, measure_univ, one_mul,
      ← Measure.map_apply (measurable_pi_apply j) measurableSet_Iic,
      (measurePreserving_eval (fun _ : Fin m ↦ unitIntervalMeasure) j).map_eq, ← Measure.real]
    exact unitIntervalMeasure_real_Iic_le u hu
  have h_iid : iIndepFun
      (fun j (ω : ((Fin n → 𝒳 × 𝒴) × (Fin m → (𝒳 × 𝒴) × 𝒴)) × (Fin m → ℝ)) ↦ ω.2 j) μ :=
    iIndepFun_comp_snd_prod (iIndepFun_pi fun _ ↦ measurable_id.aemeasurable)
  exact wcsAlgTieHeteSet_fdr_le h_cov hV_mono hV_meas hq
    (measurable_fst.comp measurable_fst)
    (measurable_pi_iff.mpr fun l ↦ measurable_fst.comp ((measurable_pi_apply l).comp
      (measurable_snd.comp measurable_fst)))
    (measurable_pi_iff.mpr fun l ↦ measurable_snd.comp ((measurable_pi_apply l).comp
      (measurable_snd.comp measurable_fst)))
    hY_le
    (fun i ↦ (map_prod_fst_comp _ _ ((measurable_pi_apply i).comp measurable_fst)).trans
      (map_ite_cal P Q_joint i))
    (fun j ↦ ((map_prod_fst_comp _ _
      (measurable_fst.comp ((measurable_pi_apply j).comp measurable_snd))).trans
        (map_ite_test P Q_joint j)).trans hQ_eq)
    (fun j ↦ iIndepFun_comp_fst_prod (iIndepFun_ite_sample j))
    measurable_snd h_unif indepFun_ite_prod_left h_iid

/-- Propensity odds-ratio supremum
`\hat{γ} := sup_{x ∈ 𝒳} max {((1-e(x))e_hat(x))/(e(x)(1-e_hat(x))),`
`(e(x)(1-e_hat(x)))/((1-e(x))e_hat(x))}` (`ite.tex:159`, with corrected parenthesization
`(1 - e(x)) * e_hat(x)`). -/
@[expose] noncomputable def propensityOddsRatioSup {𝒳 : Type*} (e_hat e : 𝒳 → ℝ) : ℝ :=
  sSup (Set.range fun x ↦
    max (((1 - e x) * e_hat x) / (e x * (1 - e_hat x)))
      ((e x * (1 - e_hat x)) / ((1 - e x) * e_hat x)))

/-- Definitional equality for `propensityOddsRatioSup`. -/
theorem propensityOddsRatioSup_def {𝒳 : Type*} (e_hat e : 𝒳 → ℝ) :
    propensityOddsRatioSup e_hat e =
      sSup (Set.range fun x ↦
        max (((1 - e x) * e_hat x) / (e x * (1 - e_hat x)))
          ((e x * (1 - e_hat x)) / ((1 - e x) * e_hat x))) :=
  rfl

private lemma iteWeight_max_ratio_eq {𝒳 : Type*} {π : ℝ} (hπ0 : π ≠ 0) (h1π : 1 - π ≠ 0)
    {e_hat e : 𝒳 → ℝ} (he : ∀ x, e x ≠ 0 ∧ 1 - e x ≠ 0)
    (he_hat : ∀ x, e_hat x ≠ 0 ∧ 1 - e_hat x ≠ 0) (x : 𝒳) :
    max (iteWeight π e_hat x / iteWeight π e x) (iteWeight π e x / iteWeight π e_hat x) =
      max (((1 - e x) * e_hat x) / (e x * (1 - e_hat x)))
        ((e x * (1 - e_hat x)) / ((1 - e x) * e_hat x)) := by
  have h1 : iteWeight π e_hat x / iteWeight π e x =
      (e x * (1 - e_hat x)) / ((1 - e x) * e_hat x) := by
    rw [iteWeight_def, iteWeight_def]
    field_simp [hπ0, h1π, (he x).1, (he x).2, (he_hat x).1, (he_hat x).2]
  have h2 : iteWeight π e x / iteWeight π e_hat x =
      ((1 - e x) * e_hat x) / (e x * (1 - e_hat x)) := by
    rw [iteWeight_def, iteWeight_def]
    field_simp [hπ0, h1π, (he x).1, (he x).2, (he_hat x).1, (he_hat x).2]
  rw [h1, h2, max_comm]

/-- Exact identification between `weightRatioSup (iteWeight π e_hat) (iteWeight π e)` and
`propensityOddsRatioSup e_hat e`. -/
theorem weightRatioSup_iteWeight_eq_propensityOddsRatioSup {𝒳 : Type*} {π : ℝ}
    (hπ0 : π ≠ 0) (h1π : 1 - π ≠ 0) {e_hat e : 𝒳 → ℝ}
    (he : ∀ x, e x ≠ 0 ∧ 1 - e x ≠ 0) (he_hat : ∀ x, e_hat x ≠ 0 ∧ 1 - e_hat x ≠ 0) :
    weightRatioSup (iteWeight π e_hat) (iteWeight π e) = propensityOddsRatioSup e_hat e := by
  rw [weightRatioSup_def, propensityOddsRatioSup_def]
  congr 1; ext r
  constructor <;> rintro ⟨x, rfl⟩ <;> refine ⟨x, ?_⟩ <;> dsimp only
  · exact (iteWeight_max_ratio_eq hπ0 h1π he he_hat x).symm
  · exact iteWeight_max_ratio_eq hπ0 h1π he he_hat x

/-- **Repaired Corollary 5.4 (`ite.tex:150-162`, deterministic pruning)**: under strong ignorability
and independent propensity score estimator `e_hat : Ω_est → 𝒳 → ℝ`, Algorithm 1 run with
`c * ((1 - e_hat θ x) / e_hat θ x)` (`0 < c`) satisfies the repaired Theorem 3.5 bound in
terms of `propensityOddsRatioSup (e_hat θ) e`. -/
theorem ite_estPropensity_tieDtm_fdr_le [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [Preorder 𝒴]
    [MeasurableSpace Ω_pop] [StandardBorelSpace Ω_pop] [MeasurableSpace Ω_est]
    {n m : ℕ} (hm : 0 < m)
    {μ_pop : Measure Ω_pop} [IsProbabilityMeasure μ_pop]
    {μ_est : Measure Ω_est} [IsProbabilityMeasure μ_est]
    {X : Ω_pop → 𝒳} {O : Bool → Ω_pop → 𝒴} {A : Ω_pop → Bool}
    (hX : Measurable X) (hO₀ : Measurable (O false)) (hO₁ : Measurable (O true)) (hA : Measurable A)
    (hUnc : IsUnconfounded A (O false) (O true) (MeasurableSpace.comap X inferInstance)
      hX.comap_le μ_pop)
    {e : 𝒳 → ℝ} (he_meas : Measurable e) (he_bounds : ∀ x, 0 < e x ∧ e x < 1)
    (he_ae : (fun ω ↦ e (X ω)) =ᵐ[μ_pop]
      propensityScore A (MeasurableSpace.comap X inferInstance) μ_pop)
    (hπ_pos : 0 < μ_pop {ω | A ω = true}) (hπ_lt : μ_pop {ω | A ω = true} < 1)
    {e_hat : Ω_est → 𝒳 → ℝ} (hehat_meas : Measurable (Function.uncurry e_hat))
    (hehat_bounds : ∀ t x, 0 < e_hat t x ∧ e_hat t x < 1)
    (hγ_bdd : ∀ t, BddAbove (Set.range fun x ↦
      max (((1 - e x) * e_hat t x) / (e x * (1 - e_hat t x)))
        ((e x * (1 - e_hat t x)) / ((1 - e x) * e_hat t x))))
    (hγ_meas : Measurable fun t ↦ propensityOddsRatioSup (e_hat t) e)
    {c : ℝ} (hc_pos : 0 < c)
    (hY_le : MeasurableSet {p : 𝒴 × 𝒴 | p.1 ≤ p.2})
    {V : 𝒳 → 𝒴 → ℝ} (hV_mono : IsMonotoneScore V) (hV_meas : Measurable (Function.uncurry V))
    {q : ℝ} (hq : 0 ≤ q) :
    let P := (μ_pop[|{ω | A ω = true}]).map (fun ω ↦ (X ω, O true ω))
    let Q_joint := (μ_pop[|{ω | A ω = false}]).map (fun ω ↦ ((X ω, O true ω), O false ω))
    let μ := μ_est.prod ((Measure.pi fun _ : Fin n ↦ P).prod (Measure.pi fun _ : Fin m ↦ Q_joint))
    ∫ ω, wcsEmpiricalFDP
      (wcsAlgTieDtmSet q (fun x ↦ c * ((1 - e_hat ω.1 x) / e_hat ω.1 x)) V
        ω.2.1 (fun l ↦ (ω.2.2 l).1.1) (fun l ↦ (ω.2.2 l).2))
      (fun j ↦ (ω.2.2 j).1.2 ≤ (ω.2.2 j).2) ∂μ ≤
      ∫ t, estWeightFDRFactor q (propensityOddsRatioSup (e_hat t) e) m ∂μ_est := by
  intro P Q_joint μ
  obtain ⟨hP_prob, hQj_prob, hQ_eq⟩ := ite_pop_measures_prob hX hO₀ hO₁ hA hπ_pos hπ_lt
  have _ := hP_prob
  have _ := hQj_prob
  obtain ⟨hπ0, hπ1⟩ := real_true_lt_one hA hπ_pos hπ_lt
  have h_cov := iteCovariateShift_of_isUnconfounded hX hO₀ hO₁ hA hUnc he_meas he_bounds he_ae
    hπ_pos hπ_lt
  set π := μ_pop.real {ω | A ω = true}
  have h_scale (t : Ω_est) := ite_prop_weight_scale_eq π c hc_pos hπ0 hπ1 (e_hat t)
  have h_set_eq (ω : Ω_est × (Fin n → 𝒳 × 𝒴) × (Fin m → (𝒳 × 𝒴) × 𝒴)) :
      wcsAlgTieDtmSet q (fun x ↦ c * ((1 - e_hat ω.1 x) / e_hat ω.1 x)) V
          ω.2.1 (fun l ↦ (ω.2.2 l).1.1) (fun l ↦ (ω.2.2 l).2) =
        wcsAlgTieDtmSet q (iteWeight π (e_hat ω.1)) V
          ω.2.1 (fun l ↦ (ω.2.2 l).1.1) (fun l ↦ (ω.2.2 l).2) := by
    rw [← (h_scale ω.1).2]
    exact (wcsAlgTieDtmSet_const_mul (h_scale ω.1).1 _ _ _ _ _ _).symm
  simp_rw [h_set_eq]
  have h_wr_eq (t : Ω_est) :
      weightRatioSup (iteWeight π (e_hat t)) (iteWeight π e) = propensityOddsRatioSup (e_hat t) e :=
    weightRatioSup_iteWeight_eq_propensityOddsRatioSup hπ0.ne' (sub_pos.mpr hπ1).ne'
      (fun x ↦ ⟨(he_bounds x).1.ne', (sub_pos.mpr (he_bounds x).2).ne'⟩)
      (fun x ↦ ⟨(hehat_bounds t x).1.ne', (sub_pos.mpr (hehat_bounds t x).2).ne'⟩)
  have h_wr_meas : Measurable fun t ↦ weightRatioSup (iteWeight π (e_hat t)) (iteWeight π e) := by
    simp_rw [h_wr_eq]; exact hγ_meas
  have h_what_meas : Measurable (Function.uncurry fun t x ↦ iteWeight π (e_hat t) x) :=
    (measurable_const.mul (measurable_const.sub hehat_meas)).div (measurable_const.mul hehat_meas)
  have h_what_pos (t : Ω_est) (x : 𝒳) : 0 < iteWeight π (e_hat t) x :=
    iteWeight_pos hπ0 hπ1 (hehat_bounds t) x
  have h_wr_bdd (t : Ω_est) : BddAbove (Set.range fun x ↦
      max (iteWeight π (e_hat t) x / iteWeight π e x)
        (iteWeight π e x / iteWeight π (e_hat t) x)) := by
    have h_eq (x : 𝒳) : max (iteWeight π (e_hat t) x / iteWeight π e x)
          (iteWeight π e x / iteWeight π (e_hat t) x) =
        max (((1 - e x) * e_hat t x) / (e x * (1 - e_hat t x)))
          ((e x * (1 - e_hat t x)) / ((1 - e x) * e_hat t x)) :=
      iteWeight_max_ratio_eq hπ0.ne' (sub_pos.mpr hπ1).ne'
        (fun y ↦ ⟨(he_bounds y).1.ne', (sub_pos.mpr (he_bounds y).2).ne'⟩)
        (fun y ↦ ⟨(hehat_bounds t y).1.ne', (sub_pos.mpr (hehat_bounds t y).2).ne'⟩) x
    simp_rw [h_eq]; exact hγ_bdd t
  have h_bound := wcsAlgTieDtmSet_randomEstWeight_fdr_le hm h_cov measurable_fst h_what_meas
    h_what_pos h_wr_bdd h_wr_meas hV_mono hV_meas hq
    (measurable_fst.comp measurable_snd)
    (measurable_pi_iff.mpr fun l ↦ measurable_fst.comp ((measurable_pi_apply l).comp
      (measurable_snd.comp measurable_snd)))
    (measurable_pi_iff.mpr fun l ↦ measurable_snd.comp ((measurable_pi_apply l).comp
      (measurable_snd.comp measurable_snd)))
    hY_le
    (indepFun_ite_prod_right (μ₁ := μ_est)
      (μ_data := (Measure.pi fun _ : Fin n ↦ P).prod (Measure.pi fun _ : Fin m ↦ Q_joint)))
    (fun i ↦ (map_prod_snd_comp _ _ ((measurable_pi_apply i).comp measurable_fst)).trans
      (map_ite_cal P Q_joint i))
    (fun j ↦ ((map_prod_snd_comp _ _
      (measurable_fst.comp ((measurable_pi_apply j).comp measurable_snd))).trans
        (map_ite_test P Q_joint j)).trans hQ_eq)
    (fun j ↦ iIndepFun_comp_snd_prod (iIndepFun_ite_sample j))
  simp_rw [h_wr_eq] at h_bound
  refine h_bound.trans_eq ?_
  have h_fst : μ.map Prod.fst = μ_est := by
    dsimp only [μ]; rw [Measure.map_fst_prod, measure_univ, one_smul]
  have h_fac_meas : Measurable fun t : Ω_est ↦
      estWeightFDRFactor q (propensityOddsRatioSup (e_hat t) e) m := by
    simp only [estWeightFDRFactor_def]
    exact measurable_const.mul ((hγ_meas.pow_const 2).div
      (measurable_const.add ((measurable_const.mul
        ((hγ_meas.pow_const 2).sub measurable_const)).div_const _)))
  change ∫ ω, estWeightFDRFactor q (propensityOddsRatioSup (e_hat ω.1) e) m ∂μ =
    ∫ t, estWeightFDRFactor q (propensityOddsRatioSup (e_hat t) e) m ∂μ_est
  rw [← integral_map measurable_fst.aemeasurable h_fac_meas.aestronglyMeasurable, h_fst]

end ObservationalKnownAndEstimatedWeights

section CounterexampleAndWitness

/-- **Erratum 4 (`ite.tex:159`, Corollary 5.4)**: the printed unparenthesized ratio
`(1 - e(x) * e_hat(x)) / (e(x) * (1 - e_hat(x)))` evaluates to `3 ≠ 1` when `e = e_hat = 1 / 2`
and to `7 / 4 < 4` when `e = 2 / 3`, `e_hat = 1 / 3`, strictly understating the true odds ratio
`max (((1 - e(x)) * e_hat(x)) / (e(x) * (1 - e_hat(x)))) ... = 4`. -/
theorem ite_propensity_ratio_typo_counterexample :
    (let e : ℝ := 1 / 2; let e_hat : ℝ := 1 / 2
     (1 - e * e_hat) / (e * (1 - e_hat)) = 3 ∧
       ((1 - e) * e_hat) / (e * (1 - e_hat)) = 1) ∧
    (let e : ℝ := 2 / 3; let e_hat : ℝ := 1 / 3
     (1 - e * e_hat) / (e * (1 - e_hat)) = 7 / 4 ∧
       max (((1 - e) * e_hat) / (e * (1 - e_hat)))
         ((e * (1 - e_hat)) / ((1 - e) * e_hat)) = 4) := by
  norm_num

/-- Concrete `[Nontrivial]` `Fin 2` super-population witness on `(Bool × Bool) × ℝ` with
covariate `X = Prod.fst ∘ Prod.fst`, treatment `A = Prod.snd ∘ Prod.fst`, potential outcome
`O(0) ≡ 1 / 2`, `O(1) ~ Unif[0, 1]`, heterogeneous propensity `e true = 3 / 4`, `e false = 1 / 4`,
verifying `IsUnconfounded`, `P ≠ Q`, and Corollary 5.3 (`ite_weight_tieDtm_fdr_le`). -/
theorem ite_weight_witness_fin2 :
    let μ_XA : Measure (Bool × Bool) :=
      (3 / 8 : ℝ≥0) • Measure.dirac (true, true) +
      (1 / 8 : ℝ≥0) • Measure.dirac (true, false) +
      (1 / 8 : ℝ≥0) • Measure.dirac (false, true) +
      (3 / 8 : ℝ≥0) • Measure.dirac (false, false)
    let μ_pop : Measure ((Bool × Bool) × ℝ) := μ_XA.prod unitIntervalMeasure
    let X : (Bool × Bool) × ℝ → Bool := fun ω ↦ ω.1.1
    let A : (Bool × Bool) × ℝ → Bool := fun ω ↦ ω.1.2
    let O : Bool → (Bool × Bool) × ℝ → ℝ := fun b ω ↦ if b then ω.2 else 1 / 2
    let e : Bool → ℝ := fun b ↦ if b then 3 / 4 else 1 / 4
    let P := (μ_pop[|{ω | A ω = true}]).map (fun ω ↦ (X ω, O true ω))
    let Q := (μ_pop[|{ω | A ω = false}]).map (fun ω ↦ (X ω, O true ω))
    let Q_joint := (μ_pop[|{ω | A ω = false}]).map (fun ω ↦ ((X ω, O true ω), O false ω))
    let μ := (Measure.pi fun _ : Fin 1 ↦ P).prod (Measure.pi fun _ : Fin 2 ↦ Q_joint)
    let V : Bool → ℝ → ℝ := fun _ y ↦ y
    IsUnconfounded A (O false) (O true) (MeasurableSpace.comap X inferInstance)
        (measurable_fst.comp measurable_fst).comap_le μ_pop ∧
      IsCovariateShift P Q (iteWeight (μ_pop.real {ω | A ω = true}) e) ∧ P ≠ Q ∧
      Nontrivial (Fin 2) ∧
      (∫ ω, wcsEmpiricalFDP
        (wcsAlgTieDtmSet (1 / 2) (fun x ↦ (1 - e x) / e x) V
          ω.1 (fun l ↦ (ω.2 l).1.1) (fun l ↦ (ω.2 l).2))
        (fun j ↦ (ω.2 j).1.2 ≤ (ω.2 j).2) ∂μ ≤ 1 / 2) := by
  intro μ_XA μ_pop X A O e P Q Q_joint μ V
  have h38 : ((3 / 8 : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal (3 / 8) := by
    rw [ENNReal.ofReal_eq_coe_nnreal (by norm_num)]; congr 1
  have h18 : ((1 / 8 : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal (1 / 8) := by
    rw [ENNReal.ofReal_eq_coe_nnreal (by norm_num)]; congr 1
  have h12 : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
  have h_sum38 : ((3 / 8 : ℝ≥0) : ℝ≥0∞) + ((1 / 8 : ℝ≥0) : ℝ≥0∞) = 1 / 2 := by
    rw [h38, h18, h12, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
  have hXA_prob : IsProbabilityMeasure μ_XA := by
    constructor
    simp only [μ_XA, FunLike.coe_add, Measure.coe_nnreal_smul_apply, Pi.add_apply,
      measure_univ, mul_one]
    have h2 : ((1 / 8 : ℝ≥0) : ℝ≥0∞) + ((3 / 8 : ℝ≥0) : ℝ≥0∞) = 1 / 2 := by
      rw [add_comm, h_sum38]
    rw [add_assoc _ ((1 / 8 : ℝ≥0) : ℝ≥0∞) ((3 / 8 : ℝ≥0) : ℝ≥0∞), h2, h_sum38]
    exact ENNReal.add_halves 1
  have hpop_prob : IsProbabilityMeasure μ_pop := Measure.prod.instIsProbabilityMeasure μ_XA _
  have hX : Measurable X := measurable_fst.comp measurable_fst
  have hA : Measurable A := measurable_snd.comp measurable_fst
  have hO₀ : Measurable (O false) := measurable_const
  have hO₁ : Measurable (O true) := measurable_snd
  have he_meas : Measurable e := Measurable.of_discrete
  have he_bd : ∀ x, 0 < e x ∧ e x < 1 := fun x ↦ by cases x <;> norm_num [e]
  have hAt_meas : MeasurableSet {ω : (Bool × Bool) × ℝ | A ω = true} :=
    hA (measurableSet_singleton true)
  have hAf_meas : MeasurableSet {ω : (Bool × Bool) × ℝ | A ω = false} :=
    hA (measurableSet_singleton false)
  have he_int : Integrable (fun ω ↦ e (X ω)) μ_pop :=
    Integrable.of_bound (he_meas.comp hX).aestronglyMeasurable 1
      (ae_of_all _ fun ω ↦ by cases h : X ω <;> norm_num [e, h])
  have hXA_pt (b t : Bool) :
      μ_XA {(b, t)} = match b, t with
        | true, true => ((3 / 8 : ℝ≥0) : ℝ≥0∞)
        | true, false => ((1 / 8 : ℝ≥0) : ℝ≥0∞)
        | false, true => ((1 / 8 : ℝ≥0) : ℝ≥0∞)
        | false, false => ((3 / 8 : ℝ≥0) : ℝ≥0∞) := by
    cases b <;> cases t <;> simp [μ_XA]
  let instΩ : MeasurableSpace ((Bool × Bool) × ℝ) := inferInstance
  have hm_set_int (m_sub : MeasurableSpace ((Bool × Bool) × ℝ))
      (hm_le : m_sub ≤
        MeasurableSpace.comap (fun ω : (Bool × Bool) × ℝ ↦ (ω.1.1, ω.2)) inferInstance)
      (s : Set ((Bool × Bool) × ℝ)) (hs : MeasurableSet[m_sub] s) :
      ∫ ω in s, {ω' | A ω' = true}.indicator (fun _ ↦ (1 : ℝ)) ω ∂μ_pop =
        ∫ ω in s, e (X ω) ∂μ_pop := by
    rcases hm_le s hs with ⟨U, hU_meas, rfl⟩
    let Ut : Set ℝ := {r | (true, r) ∈ U}
    let Uf : Set ℝ := {r | (false, r) ∈ U}
    have hUt_meas : MeasurableSet Ut := hU_meas.preimage (measurable_const.prodMk measurable_id)
    have hUf_meas : MeasurableSet Uf := hU_meas.preimage (measurable_const.prodMk measurable_id)
    have hs_eq : (fun ω : (Bool × Bool) × ℝ ↦ (ω.1.1, ω.2)) ⁻¹' U =
        (({(true, true), (true, false)} : Set (Bool × Bool)) ×ˢ Ut) ∪
        (({(false, true), (false, false)} : Set (Bool × Bool)) ×ˢ Uf) := by
      ext ω; rcases ω with ⟨⟨b, t⟩, r⟩; cases b <;> cases t <;> simp [Ut, Uf]
    have hs_disj : Disjoint
        (({(true, true), (true, false)} : Set (Bool × Bool)) ×ˢ Ut)
        (({(false, true), (false, false)} : Set (Bool × Bool)) ×ˢ Uf) :=
      Set.disjoint_left.mpr fun ω h1 h2 ↦ by
        rcases h1.1 with h | h <;> rcases h2.1 with g | g <;> simp_all
    have h_ind_eq :
        ∫ ω in (fun ω : (Bool × Bool) × ℝ ↦ (ω.1.1, ω.2)) ⁻¹' U,
          {ω' | A ω' = true}.indicator (fun _ ↦ (1 : ℝ)) ω ∂μ_pop =
        μ_pop.real (((fun ω : (Bool × Bool) × ℝ ↦ (ω.1.1, ω.2)) ⁻¹' U) ∩ {ω | A ω = true}) := by
      rw [setIntegral_indicator hAt_meas, setIntegral_const, smul_eq_mul, mul_one]
    have h_lhs_inter :
        ((fun ω : (Bool × Bool) × ℝ ↦ (ω.1.1, ω.2)) ⁻¹' U) ∩ {ω | A ω = true} =
          (({(true, true)} : Set (Bool × Bool)) ×ˢ Ut) ∪
          (({(false, true)} : Set (Bool × Bool)) ×ˢ Uf) := by
      ext ω; rcases ω with ⟨⟨b, t⟩, r⟩; cases b <;> cases t <;> simp [A, Ut, Uf]
    have h_lhs_disj : Disjoint
        (({(true, true)} : Set (Bool × Bool)) ×ˢ Ut)
        (({(false, true)} : Set (Bool × Bool)) ×ˢ Uf) :=
      Set.disjoint_left.mpr fun ω h1 h2 ↦ by
        rcases ω with ⟨⟨b, t⟩, r⟩; cases b <;> cases t <;> simp_all
    have h_lhs_val :
        μ_pop.real (((fun ω : (Bool × Bool) × ℝ ↦ (ω.1.1, ω.2)) ⁻¹' U) ∩ {ω | A ω = true}) =
          (3 / 8 : ℝ) * unitIntervalMeasure.real Ut +
            (1 / 8 : ℝ) * unitIntervalMeasure.real Uf := by
      rw [h_lhs_inter, measureReal_union h_lhs_disj
        ((measurableSet_singleton (false, true)).prod hUf_meas)]
      simp only [μ_pop, Measure.real, Measure.prod_prod, hXA_pt, h38, h18, ENNReal.toReal_mul]
      rw [ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (by norm_num)]
    have h_rhs_split :
        ∫ ω in (fun ω : (Bool × Bool) × ℝ ↦ (ω.1.1, ω.2)) ⁻¹' U, e (X ω) ∂μ_pop =
          (∫ ω in ({(true, true), (true, false)} : Set (Bool × Bool)) ×ˢ Ut, e (X ω) ∂μ_pop) +
          (∫ ω in ({(false, true), (false, false)} : Set (Bool × Bool)) ×ˢ Uf, e (X ω) ∂μ_pop) := by
      rw [hs_eq]
      exact setIntegral_union hs_disj
        (((measurableSet_singleton _).insert _).prod hUf_meas)
        he_int.integrableOn he_int.integrableOn
    have h_c1 : Set.EqOn (fun ω ↦ e (X ω)) (fun _ ↦ (3 / 4 : ℝ))
        (({(true, true), (true, false)} : Set (Bool × Bool)) ×ˢ Ut) := by
      rintro ⟨⟨b, t⟩, r⟩ hω
      rcases hω.1 with h | h <;> simp_all [X, e]
    have h_c0 : Set.EqOn (fun ω ↦ e (X ω)) (fun _ ↦ (1 / 4 : ℝ))
        (({(false, true), (false, false)} : Set (Bool × Bool)) ×ˢ Uf) := by
      rintro ⟨⟨b, t⟩, r⟩ hω
      rcases hω.1 with h | h <;> simp_all [X, e]
    have h_mu_t :
        μ_XA {(true, true), (true, false)} = (1 / 2 : ℝ≥0∞) := by
      have h_eq_u : ({(true, true), (true, false)} : Set (Bool × Bool)) =
          {(true, true)} ∪ {(true, false)} := rfl
      rw [h_eq_u, measure_union (by simp) (measurableSet_singleton _), hXA_pt, hXA_pt, h_sum38]
    have h_mu_f :
        μ_XA {(false, true), (false, false)} = (1 / 2 : ℝ≥0∞) := by
      have h_eq_u : ({(false, true), (false, false)} : Set (Bool × Bool)) =
          {(false, true)} ∪ {(false, false)} := rfl
      rw [h_eq_u, measure_union (by simp) (measurableSet_singleton _), hXA_pt, hXA_pt, add_comm,
        h_sum38]
    rw [h_ind_eq, h_lhs_val, h_rhs_split,
      setIntegral_congr_fun (((measurableSet_singleton _).insert _).prod hUt_meas) h_c1,
      setIntegral_congr_fun (((measurableSet_singleton _).insert _).prod hUf_meas) h_c0,
      setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul]
    simp only [μ_pop, Measure.real, Measure.prod_prod, h_mu_t, h_mu_f, h12, ENNReal.toReal_mul]
    rw [ENNReal.toReal_ofReal (by norm_num)]
    ring
  have ⟨hce_mX, hUnc⟩ :
      (propensityScore A (MeasurableSpace.comap X inferInstance) μ_pop =ᵐ[μ_pop]
          fun ω ↦ e (X ω)) ∧
        IsUnconfounded A (O false) (O true) (MeasurableSpace.comap X inferInstance)
          hX.comap_le μ_pop := by
    let mX := MeasurableSpace.comap X inferInstance
    let mO := MeasurableSpace.comap (fun ω ↦ (O false ω, O true ω)) inferInstance
    let mXR := MeasurableSpace.comap (fun ω : (Bool × Bool) × ℝ ↦ (ω.1.1, ω.2)) inferInstance
    have hmX_mXR : mX ≤ mXR := by
      rintro s ⟨t, ht, rfl⟩
      exact ⟨t ×ˢ Set.univ, ht.prod MeasurableSet.univ, by ext ω; simp [X]⟩
    have hmO_mXR : mO ≤ mXR := by
      rintro s ⟨U, hU, rfl⟩
      refine ⟨(fun p : Bool × ℝ ↦ ((1 / 2 : ℝ), p.2)) ⁻¹' U,
        hU.preimage (measurable_const.prodMk measurable_snd), rfl⟩
    have hmOX_le : mO ⊔ mX ≤ instΩ := sup_le (hO₀.prodMk hO₁).comap_le hX.comap_le
    have hce_mX : propensityScore A mX μ_pop =ᵐ[μ_pop] fun ω ↦ e (X ω) := by
      rw [propensityScore_def]
      refine (ae_eq_condExp_of_forall_setIntegral_eq hX.comap_le
        ((integrable_const 1).indicator hAt_meas)
        (fun _ _ _ ↦ he_int.integrableOn)
        (fun s hs _ ↦ (hm_set_int mX hmX_mXR s hs).symm)
        (show StronglyMeasurable[mX] (fun ω ↦ e (X ω)) from
          (he_meas.comp (comap_measurable X)).stronglyMeasurable).aestronglyMeasurable).symm
    have hce_sup :
        μ_pop[{ω | A ω = true}.indicator (fun _ ↦ (1 : ℝ)) | mO ⊔ mX] =ᵐ[μ_pop]
          fun ω ↦ e (X ω) := by
      refine (ae_eq_condExp_of_forall_setIntegral_eq hmOX_le
        ((integrable_const 1).indicator hAt_meas)
        (fun _ _ _ ↦ he_int.integrableOn)
        (fun s hs _ ↦ (hm_set_int (mO ⊔ mX) (sup_le hmO_mXR hmX_mXR) s hs).symm)
        (show StronglyMeasurable[mO ⊔ mX] (fun ω ↦ e (X ω)) from
          ((he_meas.comp (comap_measurable X)).mono
            (le_sup_right : mX ≤ mO ⊔ mX) le_rfl).stronglyMeasurable).aestronglyMeasurable).symm
    refine ⟨hce_mX, ?_⟩
    rw [isUnconfounded_iff]
    refine CondIndep.symm (TauCeti.Probability.condIndep_of_indicator_condExp_eq
      (hO₀.prodMk hO₁).comap_le hX.comap_le hA.comap_le fun s hs ↦ ?_)
    rcases hs with ⟨t, _, rfl⟩
    by_cases ht : true ∈ t <;> by_cases hf : false ∈ t
    · have hu : A ⁻¹' t = Set.univ := by ext ω; cases h : A ω <;> simp [h, ht, hf]
      have hu₁ := condExp_const (μ := μ_pop) hmOX_le (1 : ℝ)
      have hu₂ := condExp_const (μ := μ_pop) hX.comap_le (1 : ℝ)
      simp only [hu, Set.indicator_univ]
      rw [hu₁, hu₂]
    · have hu : A ⁻¹' t = {ω | A ω = true} := by ext ω; cases h : A ω <;> simp [h, ht, hf]
      rw [hu]; exact hce_sup.trans hce_mX.symm
    · have hu : A ⁻¹' t = {ω | A ω = false} := by ext ω; cases h : A ω <;> simp [h, ht, hf]
      rw [hu]
      refine (condExp_indicator_false_ae_eq_one_sub_propensityScore hmOX_le hA).trans ?_
      refine EventuallyEq.trans ?_
        (condExp_indicator_false_ae_eq_one_sub_propensityScore hX.comap_le hA).symm
      rw [propensityScore_def, propensityScore_def]
      exact EventuallyEq.sub EventuallyEq.rfl (hce_sup.trans hce_mX.symm)
    · have hu : A ⁻¹' t = ∅ := by ext ω; cases h : A ω <;> simp [h, ht, hf]
      simp [hu]
  have hAt_eq : {ω : (Bool × Bool) × ℝ | A ω = true} =
      ({(true, true), (false, true)} : Set (Bool × Bool)) ×ˢ Set.univ := by
    ext ω; rcases ω with ⟨⟨b, t⟩, r⟩; cases b <;> cases t <;> simp [A]
  have hAf_eq : {ω : (Bool × Bool) × ℝ | A ω = false} =
      ({(true, false), (false, false)} : Set (Bool × Bool)) ×ˢ Set.univ := by
    ext ω; rcases ω with ⟨⟨b, t⟩, r⟩; cases b <;> cases t <;> simp [A]
  have hAt_val : μ_pop {ω | A ω = true} = 1 / 2 := by
    rw [hAt_eq]
    simp only [μ_pop, Measure.prod_prod, measure_univ, mul_one]
    have h_u : ({(true, true), (false, true)} : Set (Bool × Bool)) =
        {(true, true)} ∪ {(false, true)} := rfl
    rw [h_u, measure_union (by simp) (measurableSet_singleton _), hXA_pt, hXA_pt, h_sum38]
  have hAf_val : μ_pop {ω | A ω = false} = 1 / 2 := by
    rw [hAf_eq]
    simp only [μ_pop, Measure.prod_prod, measure_univ, mul_one]
    have h_u : ({(true, false), (false, false)} : Set (Bool × Bool)) =
        {(true, false)} ∪ {(false, false)} := rfl
    rw [h_u, measure_union (by simp) (measurableSet_singleton _), hXA_pt, hXA_pt, add_comm,
      h_sum38]
  have hπ_pos : 0 < μ_pop {ω | A ω = true} := by rw [hAt_val]; norm_num
  have hπ_lt : μ_pop {ω | A ω = true} < 1 := by
    rw [hAt_val, h12, ← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (by norm_num)
  have h_cov := iteCovariateShift_of_isUnconfounded hX hO₀ hO₁ hA hUnc he_meas he_bd
    hce_mX.symm hπ_pos hπ_lt
  have hP_ne_Q : P ≠ Q := by
    intro h_eq
    have h_pt := congrArg (fun ν : Measure (Bool × ℝ) ↦ ν ({true} ×ˢ Set.univ)) h_eq
    have h_set_meas : MeasurableSet (({true} : Set Bool) ×ˢ (Set.univ : Set ℝ)) :=
      (measurableSet_singleton true).prod MeasurableSet.univ
    have h_int_t :
        {ω | A ω = true} ∩ ((fun ω ↦ (X ω, O true ω)) ⁻¹' ({true} ×ˢ Set.univ)) =
          ({(true, true)} : Set (Bool × Bool)) ×ˢ Set.univ := by
      ext ω; rcases ω with ⟨⟨b, t⟩, r⟩; cases b <;> cases t <;> simp [X, A]
    have h_int_f :
        {ω | A ω = false} ∩ ((fun ω ↦ (X ω, O true ω)) ⁻¹' ({true} ×ˢ Set.univ)) =
          ({(true, false)} : Set (Bool × Bool)) ×ˢ Set.univ := by
      ext ω; rcases ω with ⟨⟨b, t⟩, r⟩; cases b <;> cases t <;> simp [X, A]
    have hp : P ({true} ×ˢ Set.univ) = (1 / 2 : ℝ≥0∞)⁻¹ * ((3 / 8 : ℝ≥0) : ℝ≥0∞) := by
      dsimp only [P]
      rw [Measure.map_apply (hX.prodMk hO₁) h_set_meas, cond_apply hAt_meas, h_int_t, hAt_val]
      simp only [μ_pop, Measure.prod_prod, measure_univ, mul_one, hXA_pt]
    have hq_val : Q ({true} ×ˢ Set.univ) = (1 / 2 : ℝ≥0∞)⁻¹ * ((1 / 8 : ℝ≥0) : ℝ≥0∞) := by
      dsimp only [Q]
      rw [Measure.map_apply (hX.prodMk hO₁) h_set_meas, cond_apply hAf_meas, h_int_f, hAf_val]
      simp only [μ_pop, Measure.prod_prod, measure_univ, mul_one, hXA_pt]
    rw [hp, hq_val, h38, h18, h12] at h_pt
    have h_real := congrArg ENNReal.toReal h_pt
    simp only [ENNReal.toReal_mul, ENNReal.toReal_inv] at h_real
    rw [ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (by norm_num),
      ENNReal.toReal_ofReal (by norm_num)] at h_real
    norm_num at h_real
  have h_fdr := ite_weight_tieDtm_fdr_le (n := 1) (m := 2) hX hO₀ hO₁ hA hUnc he_meas he_bd
    hce_mX.symm hπ_pos hπ_lt (c := 1) zero_lt_one
    (measurableSet_le' : MeasurableSet {p : ℝ × ℝ | p.1 ≤ p.2})
    (fun _ _ _ h ↦ h) measurable_snd (by norm_num : (0 : ℝ) ≤ 1 / 2)
  simp only [one_mul] at h_fdr
  exact ⟨hUnc, h_cov, hP_ne_Q, inferInstance, h_fdr⟩

end CounterexampleAndWitness

end Papers.arxiv_2307_09291
