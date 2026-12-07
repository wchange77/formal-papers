module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ulysse Gazin, Ruth Heller, Ariane Marandon,
   Etienne Roquain, "Selecting informative conformal prediction sets with false coverage rate
   control", arXiv:2403.12295 (v2), https://arxiv.org/abs/2403.12295, DOI:
   https://doi.org/10.1093/jrsssb/qkae120. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_12295.ConformalDependence

import Papers.arxiv_2403_12295.InfoSPResults

/-!
# PRDS of Adjusted Conformal $p$-Values and Alternative Proof of `InfoSP` FCR Control

Formalizes Appendix H (`\label{sec:alternativeproof}`, Theorem `\label{th:PRDS}` and the
alternative PRDS proof of Theorem `\label{thm-gen-basic}`) of Gazin, Heller, Marandon, and
Roquain, *Selecting informative conformal prediction sets with false coverage rate control*
(`arXiv:2403.12295v2`, `GHRM24_Rev.tex`):

1. **Positive regression dependence on each single test coordinate**
   (`isPRDSOn_fullCalib_adjustedPValue`, `isPRDSOn_fullCalib_adjustedPValue_of_finite`,
   `isPRDSOn_classCalib_adjustedPValue`, `isPRDSOn_classCalib_adjustedPValue_of_finite`),
2. **Alternative proof of `InfoSP` FCR control via PRDS**, combining coordinatewise `IsPRDSOn`,
   Benjamini--Hochberg leave-one-coordinate-zero majorization stability
   (`bhCount_eq_and_le_iff_of_majorized`), and the Blanchard--Roquain conditional-monotonicity
   inverse-expectation bound (`integral_inv_le_of_superUniform_Icc_cond_monotoneOn`):
   `infoSP_fullCalib_fcr_le_via_PRDS`, `infoSP_fullCalib_fcr_le_via_PRDS_of_finite`,
   `infoSP_classCalib_fcr_le_via_PRDS`, `infoSP_classCalib_fcr_le_via_PRDS_of_finite`.

## Main declarations

- `isPRDSOn_fullCalib_adjustedPValue`, `isPRDSOn_fullCalib_adjustedPValue_of_finite`,
  `isPRDSOn_classCalib_adjustedPValue`, `isPRDSOn_classCalib_adjustedPValue_of_finite`.
- `infoSP_fullCalib_fcr_le_via_PRDS`, `infoSP_fullCalib_fcr_le_via_PRDS_of_finite`,
  `infoSP_classCalib_fcr_le_via_PRDS`, `infoSP_classCalib_fcr_le_via_PRDS_of_finite`.

## Source correspondence

From `GHRM24_Rev.tex` (`arXiv:2403.12295v2`):
- `\label{th:PRDS}`: `isPRDSOn_fullCalib_adjustedPValue`,
  `isPRDSOn_fullCalib_adjustedPValue_of_finite`, `isPRDSOn_classCalib_adjustedPValue`,
  `isPRDSOn_classCalib_adjustedPValue_of_finite`.
- `\label{sec:alternativeproof}`: `infoSP_fullCalib_fcr_le_via_PRDS`,
  `infoSP_fullCalib_fcr_le_via_PRDS_of_finite`, `infoSP_classCalib_fcr_le_via_PRDS`,
  `infoSP_classCalib_fcr_le_via_PRDS_of_finite`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped Finset

namespace Papers.arxiv_2403_12295

open Statistics

/-! ### 1. Positive regression dependence of adjusted conformal p-values -/

section PRDSAdjustedPValues

private theorem isPRDSOn_of_psi_rep {m : ℕ} {Ω 𝒴 𝒲 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝒲] {μ : Measure Ω} [IsProbabilityMeasure μ] (i : Fin m) (ℐ : Set (Set 𝒴))
    (hdown : IsDownwardClosed ℐ) {pTrue : Ω → ℝ} {p : Fin m → Ω → 𝒴 → ℝ} {W : Ω → 𝒲}
    {Ψ : ℝ → 𝒲 → Fin m → 𝒴 → ℝ} (hpTrue_meas : Measurable pTrue) (hW_meas : Measurable W)
    (hindep : IndepFun pTrue W μ)
    (hq_meas : ∀ j, j ≠ i → Measurable fun ω ↦ adjustedPValue ℐ (p j ω))
    (hΨ_meas : ∀ j, j ≠ i → Measurable fun x : ℝ × 𝒲 ↦ adjustedPValue ℐ (Ψ x.1 x.2 j))
    (hΨ_mono : ∀ w j y, MonotoneOn (fun u ↦ Ψ u w j y) (Set.Icc (0 : ℝ) 1))
    (hae : ∀ᵐ ω ∂μ, ∀ j, j ≠ i → ∀ y, p j ω y = Ψ (pTrue ω) (W ω) j y) :
    IsPRDSOn ({i} : Set (Fin m))
      (fun j ω ↦ if j = i then pTrue ω else adjustedPValue ℐ (p j ω)) μ := by
  let Φ : ℝ × 𝒲 → (Fin m → ℝ) := fun x j ↦ if j = i then x.1 else adjustedPValue ℐ (Ψ x.1 x.2 j)
  refine IsPRDSOn.of_indepFun_monotone i (Φ := Φ) (fun j ↦ by
      by_cases hj : j = i; · subst hj; simpa using hpTrue_meas
      · simpa [hj] using hq_meas j hj)
    hW_meas (by simpa using hindep) (Measurable.of_eval fun j ↦ by
      by_cases hj : j = i; · subst hj; simpa [Φ] using measurable_fst
      · simpa [Φ, hj] using hΨ_meas j hj)
    (hae.mono fun ω hω ↦ funext fun j ↦ by
      by_cases hj : j = i; · subst hj; simp [Φ]
      · simp only [Φ, hj, ↓reduceIte]; congr 1; funext y; exact hω j hj y)
    (fun w _ hu₁ _ hu₂ hu j ↦ by
      by_cases hj : j = i; · subst hj; simpa [Φ] using hu
      · simp only [Φ, hj, ↓reduceIte]
        exact adjustedPValue_mono_of_downward hdown fun y ↦ hΨ_mono w j y hu₁ hu₂ hu)

section PRDSFullCalib

variable {n m : ℕ} {Ω 𝒳 𝒴 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
  {μ : Measure Ω} [IsProbabilityMeasure μ] (S : (Fin (n + m) → 𝒳) → 𝒴 → 𝒳 → ℝ)
  (hS_inv : IsPermInvariantScore S)
  (hS_meas : Measurable fun p : (Fin (n + m) → 𝒳) × 𝒴 × 𝒳 ↦ S p.1 p.2.1 p.2.2)
  (X : Ω → Fin (n + m) → 𝒳) (Y : Ω → Fin (n + m) → 𝒴)
  (hXY_meas : Measurable fun ω (k : Fin (n + m)) ↦ (X ω k, Y ω k))
  (h_exch : IsExchangeable (fun ω k ↦ (X ω k, Y ω k)) μ)
  (hinj : ∀ᵐ ω ∂μ, Function.Injective fun k : Fin (n + m) ↦ S (X ω) (Y ω k) (X ω k))
  (ℐ : Set (Set 𝒴)) (hdown : IsDownwardClosed ℐ) (i : Fin m)
include hS_inv hS_meas hXY_meas h_exch hinj hdown

/-- Positive regression dependence (`IsPRDSOn`) on `{i}` for the mixed vector replacing the
`i`-th `ℐ`-adjusted full-calibrated conformal `p`-value by the true-label `p`-value. -/
theorem isPRDSOn_fullCalib_adjustedPValue
    (hq_meas : ∀ j : Fin m, j ≠ i →
      Measurable fun ω ↦ adjustedPValue ℐ (fullCalibP S (X ω) (Y ω) j))
    (hΨ_meas : ∀ j : Fin m, j ≠ i → ∀ k : Fin (n + 1),
      Measurable fun w : FullCalibCondSpace n 𝒴 i ↦
        adjustedPValue ℐ (fullCalibPsi n i (((k.1 + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) w j)) :
    IsPRDSOn ({i} : Set (Fin m))
      (fun j ω ↦ if j = i then fullCalibP S (X ω) (Y ω) i (Y ω (Fin.natAdd n i))
        else adjustedPValue ℐ (fullCalibP S (X ω) (Y ω) j)) μ :=
  isPRDSOn_of_psi_rep i ℐ hdown (measurable_fullCalibP_true S X Y hS_meas hXY_meas i)
    (measurable_fullCalibW S X Y hS_meas hXY_meas i)
    (indepFun_fullCalibP_fullCalibW S X Y hS_meas hXY_meas hS_inv h_exch hinj i)
    hq_meas (fun j hj ↦ measurable_adjustedPValue_fullCalibPsi ℐ i hj (hΨ_meas j hj))
    (fun w j y ↦ fullCalibPsi_mono n i w j y)
    (fullCalibP_ae_eq_fullCalibPsi S X Y i
      (hinj.mono fun _ hω ↦ hω.comp (fullCalibEmb n m i).injective))

/-- Finite-label specialization of `isPRDSOn_fullCalib_adjustedPValue`. -/
theorem isPRDSOn_fullCalib_adjustedPValue_of_finite [Finite 𝒴] :
    IsPRDSOn ({i} : Set (Fin m))
      (fun j ω ↦ if j = i then fullCalibP S (X ω) (Y ω) i (Y ω (Fin.natAdd n i))
        else adjustedPValue ℐ (fullCalibP S (X ω) (Y ω) j)) μ := by
  refine isPRDSOn_fullCalib_adjustedPValue S hS_inv hS_meas X Y hXY_meas h_exch hinj ℐ hdown i
    (fun j _ ↦ measurable_adjustedPValue_of_finite ℐ hdown fun y ↦
      measurable_fullCalibP S X Y hS_meas hXY_meas j y)
    (fun j hj k ↦ measurable_adjustedPValue_of_finite ℐ hdown fun y ↦ ?_)
  have hs : Measurable fun w : FullCalibCondSpace n 𝒴 i ↦ w.2 ⟨j, hj⟩ y :=
    (measurable_pi_apply y).comp
      ((measurable_pi_apply (⟨j, hj⟩ : {l : Fin m // l ≠ i})).comp measurable_snd)
  simpa only [fullCalibPsi_of_ne n i _ _ hj] using measurable_conformalRankTerm
    (measurable_fst (α := Fin (n + 1) → ℝ) (β := {l : Fin m // l ≠ i} → 𝒴 → ℝ)) hs _

end PRDSFullCalib

section PRDSClassCalib

variable {n m : ℕ} {Ω 𝒳 𝒴 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
  {μ : Measure Ω} [IsProbabilityMeasure μ] (S : (Fin (n + m) → 𝒳) → 𝒴 → 𝒳 → ℝ)
  (hS_inv : IsPermInvariantScore S)
  (hS_meas : ∀ y : 𝒴, Measurable fun p : (Fin (n + m) → 𝒳) × 𝒳 ↦ S p.1 y p.2)
  (X : Ω → Fin (n + m) → 𝒳) (hX_meas : Measurable X) (Y : Fin (n + m) → 𝒴)
  (h_exch : IsClassExchangeable Y X μ)
  (hinj : ∀ᵐ ω ∂μ, Function.Injective fun k : Fin (n + m) ↦ S (X ω) (Y k) (X ω k))
  (ℐ : Set (Set 𝒴)) (hdown : IsDownwardClosed ℐ) (i : Fin m)
include hS_inv hS_meas hX_meas h_exch hinj hdown

/-- Positive regression dependence (`IsPRDSOn`) on `{i}` for the mixed vector replacing the
`i`-th `ℐ`-adjusted class-calibrated conformal `p`-value by the true-label `p`-value. -/
theorem isPRDSOn_classCalib_adjustedPValue
    (hq_meas : ∀ j : Fin m, j ≠ i →
      Measurable fun ω ↦ adjustedPValue ℐ (classCalibP S (X ω) Y j))
    (hΨ_meas : ∀ j : Fin m, j ≠ i → ∀ k : Fin (classCalibCard Y i + 1),
      Measurable fun w : ClassCalibCondSpace Y i ↦
        adjustedPValue ℐ (classCalibPsi Y i
          (((k.1 + 1 : ℕ) : ℝ) / ((classCalibCard Y i + 1 : ℕ) : ℝ)) w j)) :
    IsPRDSOn ({i} : Set (Fin m))
      (fun j ω ↦ if j = i then classCalibP S (X ω) Y i (Y (Fin.natAdd n i))
        else adjustedPValue ℐ (classCalibP S (X ω) Y j)) μ :=
  isPRDSOn_of_psi_rep i ℐ hdown
    (measurable_classCalibP S X Y hS_meas hX_meas i (Y (Fin.natAdd n i)))
    (measurable_classCalibW S X Y hS_meas hX_meas i)
    (indepFun_classCalibP_classCalibW S X Y hS_meas hX_meas hS_inv h_exch hinj i)
    hq_meas (fun j hj ↦ measurable_adjustedPValue_classCalibPsi Y ℐ i hj (hΨ_meas j hj))
    (fun w j y ↦ classCalibPsi_mono Y i w j y)
    (classCalibP_ae_eq_classCalibPsi S X Y i (classCalibScores_injective_of_all S X Y hinj i))

/-- Finite-label specialization of `isPRDSOn_classCalib_adjustedPValue`. -/
theorem isPRDSOn_classCalib_adjustedPValue_of_finite [Finite 𝒴] :
    IsPRDSOn ({i} : Set (Fin m))
      (fun j ω ↦ if j = i then classCalibP S (X ω) Y i (Y (Fin.natAdd n i))
        else adjustedPValue ℐ (classCalibP S (X ω) Y j)) μ := by
  classical
  refine isPRDSOn_classCalib_adjustedPValue S hS_inv hS_meas X hX_meas Y h_exch hinj ℐ hdown i
    (fun j _ ↦ measurable_adjustedPValue_of_finite ℐ hdown fun y ↦
      measurable_classCalibP S X Y hS_meas hX_meas j y)
    (fun j hj k ↦ measurable_adjustedPValue_of_finite ℐ hdown fun y ↦ ?_)
  rcases eq_or_ne y (Y (Fin.natAdd n i)) with rfl | hy
  · have hs : Measurable fun w : ClassCalibCondSpace Y i ↦ w.2.1 ⟨j, hj⟩ :=
      (measurable_pi_apply (⟨j, hj⟩ : {l : Fin m // l ≠ i})).comp
        (measurable_fst.comp measurable_snd)
    simpa only [classCalibPsi_of_ne_same Y i _ _ hj] using
      measurable_conformalRankTerm (measurable_fst (α := Fin (classCalibCard Y i + 1) → ℝ)
        (β := ({l : Fin m // l ≠ i} → ℝ) ×
          ({l : Fin m // l ≠ i} → {y' : 𝒴 // y' ≠ Y (Fin.natAdd n i)} → ℝ))) hs _
  · simp_rw [classCalibPsi_of_ne_ne Y i _ _ hj hy]
    exact (measurable_pi_apply (⟨y, hy⟩ : {y' : 𝒴 // y' ≠ Y (Fin.natAdd n i)})).comp
      ((measurable_pi_apply (⟨j, hj⟩ : {l : Fin m // l ≠ i})).comp
        (measurable_snd.comp measurable_snd))

end PRDSClassCalib
end PRDSAdjustedPValues

/-! ### 2. Alternative proof of InfoSP FCR control via PRDS -/

private theorem infoSP_fcr_le_of_isPRDSOn {m : ℕ} (hm : 0 < m) {Ω 𝒴 : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (p : Ω → Fin m → 𝒴 → ℝ) (Y : Ω → Fin m → 𝒴) (ℐ : Set (Set 𝒴))
    {α : ℝ} (hα0 : 0 ≤ α)
    (hp_true_meas : ∀ i : Fin m, Measurable fun ω ↦ p ω i (Y ω i))
    (hp_true_le : ∀ i : Fin m, ∀ᵐ ω ∂μ, p ω i (Y ω i) ≤ 1)
    (hp_true_superUnif : ∀ i : Fin m, ∀ u ∈ Set.Icc (0 : ℝ) 1,
      μ.real {ω | p ω i (Y ω i) ≤ u} ≤ u)
    (hq_meas : ∀ j : Fin m, Measurable fun ω ↦ adjustedPValue ℐ (p ω j))
    (hprds : ∀ i : Fin m, IsPRDSOn ({i} : Set (Fin m))
      (fun j ω ↦ if j = i then p ω i (Y ω i) else adjustedPValue ℐ (p ω j)) μ) :
    selectiveFCR μ (fun ω ↦ infoSPProc ℐ (p ω) α) Y ≤ α := by
  classical
  let q : Ω → Fin m → ℝ := fun ω j ↦ adjustedPValue ℐ (p ω j)
  let q0 : Fin m → Ω → Fin m → ℝ := fun i ω ↦ Function.update (q ω) i 0
  let U : Fin m → Ω → ℝ := fun i ω ↦ p ω i (Y ω i)
  let V : Fin m → Ω → ℝ := fun i ω ↦ (bhCount α (q0 i ω) : ℝ)
  let c : ℝ := α / (m : ℝ)
  have hc : 0 ≤ c := div_nonneg hα0 (Nat.cast_nonneg m)
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hq0_meas : ∀ i j : Fin m, Measurable fun ω ↦ q0 i ω j := fun i j ↦ by
    by_cases hj : j = i
    · subst hj; simp [q0]
    · simpa [q0, hj] using hq_meas j
  have hV_meas : ∀ i : Fin m, Measurable (V i) := fun i ↦
    (Measurable.of_discrete (f := fun k : ℕ ↦ (k : ℝ))).comp
      (measurable_bhCount α (hq0_meas i))
  have h1_le_K : ∀ i ω, 1 ≤ bhCount α (q0 i ω) := fun i ω ↦ by
    rw [bhCount_def]
    refine le_stepUpCount_of_le_card_filter _ _ le_rfl
      (by simp only [Fintype.card_fin]; exact hm) ?_
    refine Finset.one_le_card.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    simpa [q0] using bhThreshold_nonneg (Fin m) hα0 1
  have h_each : ∀ i : Fin m,
      Integrable (fun ω ↦ if U i ω ≤ c * V i ω then (V i ω)⁻¹ else 0) μ ∧
        ∫ ω, (if U i ω ≤ c * V i ω then (V i ω)⁻¹ else 0) ∂μ ≤ c := by
    intro i
    let P_i : Fin m → Ω → ℝ := fun j ω ↦ if j = i then U i ω else q ω j
    have hPi_meas : ∀ j, Measurable (P_i j) := fun j ↦ by
      by_cases hj : j = i
      · subst hj; simpa [P_i] using hp_true_meas j
      · simpa [P_i, hj] using hq_meas j
    have hPi_pos : ∀ᵐ ω ∂μ, 0 < P_i i ω := by
      have h0 : μ {ω | U i ω ≤ 0} = 0 := by
        rw [← measureReal_eq_zero_iff]
        exact le_antisymm (hp_true_superUnif i 0 ⟨le_rfl, zero_le_one⟩)
          MeasureTheory.measureReal_nonneg
      have hcompl : {ω | ¬ 0 < U i ω} = {ω | U i ω ≤ 0} := by ext ω; simp [not_lt]
      filter_upwards [ae_iff.mpr (hcompl ▸ h0)] with ω hω
      simpa [P_i] using hω
    have hPi_Icc : ∀ᵐ ω ∂μ, P_i i ω ∈ Set.Icc (0 : ℝ) 1 := by
      filter_upwards [hPi_pos, hp_true_le i] with ω h0 h1
      exact ⟨h0.le, by simpa [P_i] using h1⟩
    have hcond : ∀ r > 0, MonotoneOn
        (fun u ↦ (μ[|{ω | U i ω ≤ u}]).real {ω | V i ω < r}) (Set.Icc (0 : ℝ) 1) := by
      intro r _
      let D : Set (Fin m → ℝ) := {v : Fin m → ℝ | (bhCount α (Function.update v i 0) : ℝ) < r}
      have hD_up : IsUpperSet D :=
          fun v₁ v₂ hv (hv₁ : (bhCount α (Function.update v₁ i 0) : ℝ) < r) ↦
        lt_of_le_of_lt (Nat.cast_le.mpr (bhCount_anti_pvalues α fun j ↦ by
          by_cases hj : j = i
          · subst hj; simp
          · simp [hj, hv j])) hv₁
      have hD_meas : MeasurableSet D := measurableSet_lt
        ((Measurable.of_discrete (f := fun k : ℕ ↦ (k : ℝ))).comp
          (measurable_bhCount α fun j ↦ by
            by_cases hj : j = i
            · subst hj; simp
            · simpa [hj] using measurable_pi_apply j))
        measurable_const
      have h_eq_cond := ((hprds i).monotoneOn_cond (Set.mem_singleton i) hPi_meas hPi_Icc
        hD_up hD_meas).2
      have hset_V : ∀ ω, (fun j ↦ P_i j ω) ∈ D ↔ V i ω < r := fun ω ↦ by
        have hupd : Function.update (fun j ↦ P_i j ω) i 0 = q0 i ω := by
          ext j
          by_cases hj : j = i
          · subst hj; simp [q0]
          · simp [P_i, q0, hj]
        simp [D, V, hupd]
      have h_eq_cond' : MonotoneOn
          (fun u ↦ (μ[|{ω | P_i i ω ≤ u}]).real {ω | (fun j ↦ P_i j ω) ∈ D})
          (Set.Icc (0 : ℝ) 1) := h_eq_cond
      simpa only [P_i, ↓reduceIte, hset_V] using h_eq_cond'
    exact ⟨integrable_inv_of_superUniform_Icc_cond_monotoneOn (hp_true_meas i) (hV_meas i)
        (fun _ ↦ Nat.cast_nonneg _) (hp_true_le i) (hp_true_superUnif i) hc hcond,
      integral_inv_le_of_superUniform_Icc_cond_monotoneOn (hp_true_meas i) (hV_meas i)
        (fun _ ↦ Nat.cast_nonneg _) (hp_true_le i) (hp_true_superUnif i) hc hcond⟩
  have hpointwise : ∀ ω,
      selectiveFCP (infoSPProc ℐ (p ω) α) (Y ω) ≤
        ∑ i : Fin m, if U i ω ≤ c * V i ω then (V i ω)⁻¹ else 0 := by
    intro ω
    let R : Finset (Fin m) := infoSPSelection ℐ (p ω) α
    rw [selectiveFCP_def, infoSPProc_sel]
    have hnum_eq :
        ((#(@Finset.filter (Fin m) (fun i ↦ Y ω i ∉ (infoSPProc ℐ (p ω) α).pred i)
          (Classical.decPred _) R) : ℕ) : ℝ) / ((max 1 #R : ℕ) : ℝ) =
        ∑ i ∈ R, if U i ω ≤ α * (#R : ℝ) / (m : ℝ) then ((max 1 #R : ℕ) : ℝ)⁻¹ else 0 := by
      rw [Finset.card_filter, Nat.cast_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [infoSPProc_pred, infoSPThreshold_def, Fintype.card_fin, mem_conformalPredSet_iff,
        not_lt]
      split_ifs <;> simp [div_eq_mul_inv, R]
    change ((#(@Finset.filter (Fin m) (fun i ↦ Y ω i ∉ (infoSPProc ℐ (p ω) α).pred i)
      (Classical.decPred _) R) : ℕ) : ℝ) / ((max 1 #R : ℕ) : ℝ) ≤ _
    rw [hnum_eq]
    have hsum_eq :
        ∑ i ∈ R, (if U i ω ≤ α * (#R : ℝ) / (m : ℝ) then ((max 1 #R : ℕ) : ℝ)⁻¹ else 0) =
        ∑ i ∈ R, if U i ω ≤ c * V i ω then (V i ω)⁻¹ else 0 := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hmaj : ∀ j, (q ω j ≤ q ω i → q0 i ω j ≤ q ω j) ∧
          (q ω i < q ω j → q0 i ω j = q ω j) := fun j ↦ by
        by_cases hj : j = i
        · subst hj
          exact ⟨fun _ ↦ by simpa [q0] using adjustedPValue_nonneg ℐ (p ω j),
            fun h ↦ absurd h (lt_irrefl _)⟩
        · simp [q0, hj]
      have hstab := bhCount_eq_and_le_iff_of_majorized i hmaj hα0
      have hi_bh : i ∈ bhRejectionSet α (q ω) := hi
      have hqi := (hstab.2.2.2.mp hi_bh)
      have hcnt_eq : bhCount α (q ω) = bhCount α (q0 i ω) := hstab.2.1 hqi
      have hR_card : #R = bhCount α (q0 i ω) := by
        calc #R = #(bhRejectionSet α (q ω)) := rfl
          _ = bhCount α (q ω) := card_bhRejectionSet hα0 _
          _ = bhCount α (q0 i ω) := hcnt_eq
      have hmax_R : ((max 1 #R : ℕ) : ℝ) = V i ω := by
        rw [hR_card, max_eq_right (h1_le_K i ω)]
      have hthr_eq : α * (#R : ℝ) / (m : ℝ) = c * V i ω := by
        rw [hR_card]
        simp only [c, V]
        ring
      rw [hmax_R, hthr_eq]
    rw [hsum_eq]
    exact Finset.sum_le_univ_sum_of_nonneg fun i ↦ by split_ifs <;> positivity
  have hint_fcp := integrable_selectiveFCP_infoSPProc (μ := μ) ℐ α hq_meas hp_true_meas
  rw [selectiveFCR_def]
  calc ∫ ω, selectiveFCP (infoSPProc ℐ (p ω) α) (Y ω) ∂μ
      ≤ ∫ ω, ∑ i : Fin m, (if U i ω ≤ c * V i ω then (V i ω)⁻¹ else 0) ∂μ :=
        integral_mono hint_fcp (integrable_finsetSum Finset.univ fun i _ ↦ (h_each i).1)
          hpointwise
    _ = ∑ i : Fin m, ∫ ω, (if U i ω ≤ c * V i ω then (V i ω)⁻¹ else 0) ∂μ :=
        integral_finsetSum Finset.univ fun i _ ↦ (h_each i).1
    _ ≤ ∑ _i : Fin m, c := Finset.sum_le_sum fun i _ ↦ (h_each i).2
    _ = α := by
        simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, c]
        field_simp [hm_pos.ne']

/-- Finite-sample FCR control for full-calibrated `InfoSP` under exchangeability proved directly
from `isPRDSOn_fullCalib_adjustedPValue`, BH majorization stability, and conditional-monotonicity
inverse-expectation bounds. -/
theorem infoSP_fullCalib_fcr_le_via_PRDS {n m : ℕ} (hm : 0 < m)
    {Ω 𝒳 𝒴 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {S : (Fin (n + m) → 𝒳) → 𝒴 → 𝒳 → ℝ} (hS_inv : IsPermInvariantScore S)
    (hS_meas : Measurable fun p : (Fin (n + m) → 𝒳) × 𝒴 × 𝒳 ↦ S p.1 p.2.1 p.2.2)
    {X : Ω → Fin (n + m) → 𝒳} {Y : Ω → Fin (n + m) → 𝒴}
    (hXY_meas : Measurable fun ω (k : Fin (n + m)) ↦ (X ω k, Y ω k))
    (h_exch : IsExchangeable (fun ω k ↦ (X ω k, Y ω k)) μ)
    (hinj : ∀ᵐ ω ∂μ, Function.Injective fun k : Fin (n + m) ↦ S (X ω) (Y ω k) (X ω k))
    (ℐ : Set (Set 𝒴)) (hdown : IsDownwardClosed ℐ) {α : ℝ} (hα0 : 0 ≤ α)
    (hq_meas : ∀ j : Fin m, Measurable fun ω ↦ adjustedPValue ℐ (fullCalibP S (X ω) (Y ω) j))
    (hΨ_meas : ∀ i j : Fin m, j ≠ i → ∀ k : Fin (n + 1),
      Measurable fun w : FullCalibCondSpace n 𝒴 i ↦
        adjustedPValue ℐ (fullCalibPsi n i (((k.1 + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) w j)) :
    selectiveFCR μ (fun ω ↦ infoSPProc ℐ (fullCalibP S (X ω) (Y ω)) α)
      (fun ω i ↦ Y ω (testIdx i)) ≤ α :=
  infoSP_fcr_le_of_isPRDSOn hm (fun ω ↦ fullCalibP S (X ω) (Y ω)) (fun ω i ↦ Y ω (testIdx i)) ℐ
    hα0 (fun i ↦ measurable_fullCalibP_true S X Y hS_meas hXY_meas i)
    (fun _ ↦ ae_of_all μ fun _ ↦ fullCalibratedPValue_le_one _ _ _ _ _)
    (fun i _ ht ↦ fullCalibP_superUniform S X Y hS_meas hXY_meas hS_inv h_exch hinj i ht)
    hq_meas
    (fun i ↦ isPRDSOn_fullCalib_adjustedPValue S hS_inv hS_meas X Y hXY_meas h_exch hinj ℐ
      hdown i (fun j _ ↦ hq_meas j) (hΨ_meas i))

/-- Finite-sample FCR control for class-calibrated `InfoSP` in the class-conditional model proved
directly from `isPRDSOn_classCalib_adjustedPValue`, BH majorization stability, and
conditional-monotonicity inverse-expectation bounds. -/
theorem infoSP_classCalib_fcr_le_via_PRDS {n m : ℕ} (hm : 0 < m)
    {Ω 𝒳 𝒴 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {S : (Fin (n + m) → 𝒳) → 𝒴 → 𝒳 → ℝ} (hS_inv : IsPermInvariantScore S)
    (hS_meas : ∀ y : 𝒴, Measurable fun p : (Fin (n + m) → 𝒳) × 𝒳 ↦ S p.1 y p.2)
    {X : Ω → Fin (n + m) → 𝒳} (hX_meas : Measurable X) (Y : Fin (n + m) → 𝒴)
    (h_exch : IsClassExchangeable Y X μ)
    (hinj : ∀ᵐ ω ∂μ, Function.Injective fun k : Fin (n + m) ↦ S (X ω) (Y k) (X ω k))
    (ℐ : Set (Set 𝒴)) (hdown : IsDownwardClosed ℐ) {α : ℝ} (hα0 : 0 ≤ α)
    (hq_meas : ∀ j : Fin m, Measurable fun ω ↦ adjustedPValue ℐ (classCalibP S (X ω) Y j))
    (hΨ_meas : ∀ i j : Fin m, j ≠ i → ∀ k : Fin (classCalibCard Y i + 1),
      Measurable fun w : ClassCalibCondSpace Y i ↦
        adjustedPValue ℐ (classCalibPsi Y i
          (((k.1 + 1 : ℕ) : ℝ) / ((classCalibCard Y i + 1 : ℕ) : ℝ)) w j)) :
    selectiveFCR μ (fun ω ↦ infoSPProc ℐ (classCalibP S (X ω) Y) α)
      (fun _ i ↦ Y (testIdx i)) ≤ α :=
  infoSP_fcr_le_of_isPRDSOn hm (fun ω ↦ classCalibP S (X ω) Y) (fun _ i ↦ Y (testIdx i)) ℐ hα0
    (fun i ↦ measurable_classCalibP S X Y hS_meas hX_meas i (Y (Fin.natAdd n i)))
    (fun _ ↦ ae_of_all μ fun _ ↦ classCalibratedPValue_le_one _ _ _ _ _)
    (fun i _ ht ↦ classCalibP_superUniform S X Y hS_meas hX_meas hS_inv h_exch hinj i ht)
    hq_meas
    (fun i ↦ isPRDSOn_classCalib_adjustedPValue S hS_inv hS_meas X hX_meas Y h_exch hinj ℐ
      hdown i (fun j _ ↦ hq_meas j) (hΨ_meas i))



/-- Finite-label specialization of `infoSP_fullCalib_fcr_le_via_PRDS` with automatic measurability
of `ℐ`-adjusted `p`-values. -/
theorem infoSP_fullCalib_fcr_le_via_PRDS_of_finite {n m : ℕ} (hm : 0 < m)
    {Ω 𝒳 𝒴 : Type*} [Finite 𝒴] [MeasurableSpace Ω] [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {S : (Fin (n + m) → 𝒳) → 𝒴 → 𝒳 → ℝ} (hS_inv : IsPermInvariantScore S)
    (hS_meas : Measurable fun p : (Fin (n + m) → 𝒳) × 𝒴 × 𝒳 ↦ S p.1 p.2.1 p.2.2)
    {X : Ω → Fin (n + m) → 𝒳} {Y : Ω → Fin (n + m) → 𝒴}
    (hXY_meas : Measurable fun ω (k : Fin (n + m)) ↦ (X ω k, Y ω k))
    (h_exch : IsExchangeable (fun ω k ↦ (X ω k, Y ω k)) μ)
    (hinj : ∀ᵐ ω ∂μ, Function.Injective fun k : Fin (n + m) ↦ S (X ω) (Y ω k) (X ω k))
    (ℐ : Set (Set 𝒴)) (hdown : IsDownwardClosed ℐ) {α : ℝ} (hα0 : 0 ≤ α) :
    selectiveFCR μ (fun ω ↦ infoSPProc ℐ (fullCalibP S (X ω) (Y ω)) α)
      (fun ω i ↦ Y ω (testIdx i)) ≤ α :=
  infoSP_fcr_le_of_isPRDSOn hm (fun ω ↦ fullCalibP S (X ω) (Y ω)) (fun ω i ↦ Y ω (testIdx i)) ℐ
    hα0 (fun i ↦ measurable_fullCalibP_true S X Y hS_meas hXY_meas i)
    (fun _ ↦ ae_of_all μ fun _ ↦ fullCalibratedPValue_le_one _ _ _ _ _)
    (fun i _ ht ↦ fullCalibP_superUniform S X Y hS_meas hXY_meas hS_inv h_exch hinj i ht)
    (fun j ↦ measurable_adjustedPValue_of_finite ℐ hdown fun y ↦
      measurable_fullCalibP S X Y hS_meas hXY_meas j y)
    (fun i ↦ isPRDSOn_fullCalib_adjustedPValue_of_finite S hS_inv hS_meas X Y hXY_meas h_exch hinj
      ℐ hdown i)

/-- Finite-label specialization of `infoSP_classCalib_fcr_le_via_PRDS` with automatic measurability
of `ℐ`-adjusted `p`-values. -/
theorem infoSP_classCalib_fcr_le_via_PRDS_of_finite {n m : ℕ} (hm : 0 < m)
    {Ω 𝒳 𝒴 : Type*} [Finite 𝒴] [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {S : (Fin (n + m) → 𝒳) → 𝒴 → 𝒳 → ℝ} (hS_inv : IsPermInvariantScore S)
    (hS_meas : ∀ y : 𝒴, Measurable fun p : (Fin (n + m) → 𝒳) × 𝒳 ↦ S p.1 y p.2)
    {X : Ω → Fin (n + m) → 𝒳} (hX_meas : Measurable X) (Y : Fin (n + m) → 𝒴)
    (h_exch : IsClassExchangeable Y X μ)
    (hinj : ∀ᵐ ω ∂μ, Function.Injective fun k : Fin (n + m) ↦ S (X ω) (Y k) (X ω k))
    (ℐ : Set (Set 𝒴)) (hdown : IsDownwardClosed ℐ) {α : ℝ} (hα0 : 0 ≤ α) :
    selectiveFCR μ (fun ω ↦ infoSPProc ℐ (classCalibP S (X ω) Y) α)
      (fun _ i ↦ Y (testIdx i)) ≤ α :=
  infoSP_fcr_le_of_isPRDSOn hm (fun ω ↦ classCalibP S (X ω) Y) (fun _ i ↦ Y (testIdx i)) ℐ hα0
    (fun i ↦ measurable_classCalibP S X Y hS_meas hX_meas i (Y (Fin.natAdd n i)))
    (fun _ ↦ ae_of_all μ fun _ ↦ classCalibratedPValue_le_one _ _ _ _ _)
    (fun i _ ht ↦ classCalibP_superUniform S X Y hS_meas hX_meas hS_inv h_exch hinj i ht)
    (fun j ↦ measurable_adjustedPValue_of_finite ℐ hdown fun y ↦
      measurable_classCalibP S X Y hS_meas hX_meas j y)
    (fun i ↦ isPRDSOn_classCalib_adjustedPValue_of_finite S hS_inv hS_meas X hX_meas Y h_exch hinj
      ℐ hdown i)

end Papers.arxiv_2403_12295
