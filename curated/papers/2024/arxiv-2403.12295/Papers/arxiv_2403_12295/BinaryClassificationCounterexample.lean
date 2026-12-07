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

public import Papers.arxiv_2403_12295.BinaryClassificationExactFCR

import Mathlib.Probability.Independence.Integration

/-!
# Counterexample to Proposition `prop:InfoSPClassif` and Exact Equality Witness

Formalizes the concrete i.i.d. continuous-covariate binary classification model and establishes:

1. `prop_InfoSPClassif_counterexample`: a complete compiling disproof of the overly
   strong equality claimed in `Proposition \label{prop:InfoSPClassif}`
   (`GHRM24_Rev.tex`, lines 901--906). On `n = 3, m = 1, α = 1/2`
   with `X_j ~ Unif([0, 1])`, `Y_j ~ Unif(Fin 2)` independent, and `S 0 x = min 1 (max 0 x)`,
   `S 1 x = 1 - S 0 x`, ALL original hypotheses hold (`S 0 x + S 1 x = 1`, `0 ≤ S k x`,
   `HasNoScoreTies`, `p₀ = 1/2`, `(3 + 1) * (1/2) / 1 = 2 ∈ ℤ`), yet
   `selectiveFCR = 13 / 32 ≠ 15 / 32 = (1 / 2) * (1 - (1 - 1 / 2) ^ (3 + 1))`.
2. `binary_classif_exact_fcr_nonvacuous`: a positive witness on `n = 1, m = 1, α = 1/2`
   verifying the sharp repaired exact equality
   `infoSP_binaryClassif_fcr_eq_of_mul_le_one`
   (`(1 + 1) * (1 / 2) = 1 ≤ 1`, `p₀ = 1 / 2`, giving exact `selectiveFCR = 3 / 8`).

## Main declarations

- `binClassifUnifMeasure`, `binClassifUnifMeasure_def`,
  `binClassifCoinMeasure`, `binClassifCoinMeasure_def`,
  `binClassifModelMeasure`, `binClassifModelMeasure_def`,
  `clipBinaryScore`, `clipBinaryScore_def`.
- `isProbabilityMeasure_binClassifUnifMeasure`,
  `isProbabilityMeasure_binClassifCoinMeasure`,
  `isProbabilityMeasure_binClassifModelMeasure`,
  `clipBinaryScore_properties`,
  `binClassifModel_hasNoScoreTies`,
  `binClassifModel_prob_eq_half`.
- `prop_InfoSPClassif_counterexample`,
  `binary_classif_exact_fcr_nonvacuous`.

## Source correspondence

From `GHRM24_Rev.tex`:
- `\label{subsec:min-iid}`, `\label{prop:InfoSPClassif}` (lines 901--906) and
  `\label{proof:prop:InfoSPClassif}` (line 1480):
  `prop_InfoSPClassif_counterexample`, `binary_classif_exact_fcr_nonvacuous`.

## Formalization notes

Documents the counterexample (`13 / 32 ≠ 15 / 32`) showing that Proposition 5.1
requires `(n + 1) * α ≤ 1` (or `p₀ = 1`, more generally `k * K_i ≤ n' + 1` a.s. on
`{R_{n+i} > 1}`) in addition to `(n + 1) * α / m ∈ ℤ`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped Finset ENNReal NNReal

namespace Papers.arxiv_2403_12295

open Statistics

/-! ### 1. Canonical continuous-covariate binary i.i.d. model -/

section CanonicalModel

/-- Uniform Lebesgue probability measure on `[0, 1]`. -/
noncomputable def binClassifUnifMeasure : Measure ℝ :=
  volume.restrict (Set.Icc (0 : ℝ) 1)

/-- Definitional equality for `binClassifUnifMeasure`. -/
theorem binClassifUnifMeasure_def :
    binClassifUnifMeasure = volume.restrict (Set.Icc (0 : ℝ) 1) := rfl

/-- Fair coin probability measure on `Fin 2`. -/
noncomputable def binClassifCoinMeasure : Measure (Fin 2) :=
  ((1 / 2 : ℝ≥0) : ℝ≥0∞) • Measure.dirac 0 + ((1 / 2 : ℝ≥0) : ℝ≥0∞) • Measure.dirac 1

/-- Definitional equality for `binClassifCoinMeasure`. -/
theorem binClassifCoinMeasure_def :
    binClassifCoinMeasure =
      ((1 / 2 : ℝ≥0) : ℝ≥0∞) • Measure.dirac 0 + ((1 / 2 : ℝ≥0) : ℝ≥0∞) • Measure.dirac 1 := rfl

/-- Product i.i.d. measure `(Unif([0, 1]) × Unif(Fin 2))^{\otimes (n + 1)}`. -/
noncomputable def binClassifModelMeasure (n : ℕ) : Measure (Fin (n + 1) → ℝ × Fin 2) :=
  Measure.pi fun _ : Fin (n + 1) ↦ binClassifUnifMeasure.prod binClassifCoinMeasure

/-- Definitional equality for `binClassifModelMeasure`. -/
theorem binClassifModelMeasure_def (n : ℕ) :
    binClassifModelMeasure n =
      Measure.pi fun _ : Fin (n + 1) ↦ binClassifUnifMeasure.prod binClassifCoinMeasure := rfl

/-- Clipped binary score `S 0 x = min 1 (max 0 x)`, `S 1 x = 1 - min 1 (max 0 x)`. -/
def clipBinaryScore (k : Fin 2) (x : ℝ) : ℝ :=
  if k = 0 then min 1 (max 0 x) else 1 - min 1 (max 0 x)

/-- Definitional equality for `clipBinaryScore`. -/
theorem clipBinaryScore_def (k : Fin 2) (x : ℝ) :
    clipBinaryScore k x = if k = 0 then min 1 (max 0 x) else 1 - min 1 (max 0 x) := rfl

/-- `binClassifUnifMeasure` is a probability measure. -/
theorem isProbabilityMeasure_binClassifUnifMeasure :
    IsProbabilityMeasure binClassifUnifMeasure :=
  ⟨by rw [binClassifUnifMeasure_def]; simp [Real.volume_Icc]⟩

/-- `binClassifCoinMeasure` is a probability measure. -/
theorem isProbabilityMeasure_binClassifCoinMeasure :
    IsProbabilityMeasure binClassifCoinMeasure := ⟨by
  rw [binClassifCoinMeasure_def]
  simp only [add_apply, smul_apply,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul,
    mul_one]
  exact_mod_cast (by norm_num : ((1 / 2 : ℝ≥0) + (1 / 2 : ℝ≥0) : ℝ≥0) = 1)⟩

/-- `binClassifModelMeasure n` is a probability measure. -/
theorem isProbabilityMeasure_binClassifModelMeasure (n : ℕ) :
    IsProbabilityMeasure (binClassifModelMeasure n) := by
  have : IsProbabilityMeasure binClassifUnifMeasure := isProbabilityMeasure_binClassifUnifMeasure
  have : IsProbabilityMeasure binClassifCoinMeasure := isProbabilityMeasure_binClassifCoinMeasure
  rw [binClassifModelMeasure_def]
  exact Measure.pi.instIsProbabilityMeasure _

/-- Measurability, unit-sum, and nonnegativity properties of `clipBinaryScore`. -/
theorem clipBinaryScore_properties :
    (∀ k : Fin 2, Measurable (clipBinaryScore k)) ∧
    (∀ x : ℝ, clipBinaryScore 0 x + clipBinaryScore 1 x = 1) ∧
    (∀ (k : Fin 2) (x : ℝ), 0 ≤ clipBinaryScore k x) := by
  refine ⟨fun k ↦ ?_, fun x ↦ by simp [clipBinaryScore_def], fun k x ↦ ?_⟩
  · by_cases hk : k = 0
    · subst hk
      have h0 : clipBinaryScore 0 = fun x ↦ min 1 (max 0 x) := by ext x; simp [clipBinaryScore_def]
      rw [h0]
      exact measurable_const.min (measurable_const.max measurable_id)
    · have hk1 : k = 1 := by omega
      subst hk1
      have h1 : clipBinaryScore 1 = fun x ↦ 1 - min 1 (max 0 x) := by
        ext x; simp [clipBinaryScore_def]
      rw [h1]
      exact measurable_const.sub (measurable_const.min (measurable_const.max measurable_id))
  · by_cases hk : k = 0
    · subst hk
      rw [clipBinaryScore_def, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      exact le_min zero_le_one (le_max_left 0 x)
    · have hk1 : k = 1 := by omega
      subst hk1
      rw [clipBinaryScore_def, ite_eq_right_iff.mpr fun h ↦ absurd h (by decide), sub_nonneg]
      exact min_le_left 1 (max 0 x)

/-- Almost-sure absence of score ties for `clipBinaryScore` under `binClassifModelMeasure n`. -/
theorem binClassifModel_hasNoScoreTies (n : ℕ) :
    HasNoScoreTies clipBinaryScore
      (fun k (ω : Fin (n + 1) → ℝ × Fin 2) ↦ (ω k).1)
      (fun k (ω : Fin (n + 1) → ℝ × Fin 2) ↦ (ω k).2)
      (binClassifModelMeasure n) := by
  let μ : Measure (Fin (n + 1) → ℝ × Fin 2) := binClassifModelMeasure n
  let X : (Fin (n + 1) → ℝ × Fin 2) → Fin (n + 1) → ℝ := fun ω k ↦ (ω k).1
  let Y : (Fin (n + 1) → ℝ × Fin 2) → Fin (n + 1) → Fin 2 := fun ω k ↦ (ω k).2
  have : IsProbabilityMeasure binClassifUnifMeasure := isProbabilityMeasure_binClassifUnifMeasure
  have : IsProbabilityMeasure binClassifCoinMeasure := isProbabilityMeasure_binClassifCoinMeasure
  have : IsProbabilityMeasure μ := isProbabilityMeasure_binClassifModelMeasure n
  have h_indep : iIndepFun (fun (k : Fin (n + 1)) (ω : Fin (n + 1) → ℝ × Fin 2) ↦ ω k) μ := by
    rw [show μ = Measure.pi fun _ : Fin (n + 1) ↦ binClassifUnifMeasure.prod binClassifCoinMeasure
      from binClassifModelMeasure_def n]
    exact iIndepFun_pi fun _ ↦ measurable_id.aemeasurable
  have hX_meas : Measurable X :=
    Measurable.of_eval fun k ↦ measurable_fst.comp (measurable_pi_apply k)
  have hunif_sing : ∀ t : ℝ, binClassifUnifMeasure {t} = 0 := fun t ↦ by
    rw [binClassifUnifMeasure_def, Measure.restrict_apply (measurableSet_singleton t)]
    exact measure_mono_null Set.inter_subset_left Real.volume_singleton
  have hmap_k : ∀ k : Fin (n + 1),
      Measure.map (fun ω ↦ X ω k) μ = binClassifUnifMeasure := fun k ↦ by
    have h_ev := (measurePreserving_eval
      (fun _ : Fin (n + 1) ↦ binClassifUnifMeasure.prod binClassifCoinMeasure) k).map_eq
    have hfst : Measure.map Prod.fst (binClassifUnifMeasure.prod binClassifCoinMeasure) =
        binClassifUnifMeasure := by
      rw [Measure.map_fst_prod, measure_univ, one_smul]
    have hcomp : (fun ω : Fin (n + 1) → ℝ × Fin 2 ↦ X ω k) =
        Prod.fst ∘ (Function.eval k) := rfl
    rw [hcomp, ← Measure.map_map measurable_fst (measurable_pi_apply k)]
    change Measure.map Prod.fst (Measure.map (Function.eval k)
      (Measure.pi fun _ ↦ binClassifUnifMeasure.prod binClassifCoinMeasure)) = _
    rw [h_ev, hfst]
  have h_Icc : ∀ᵐ ω ∂μ, ∀ k : Fin (n + 1), X ω k ∈ Set.Icc (0 : ℝ) 1 := by
    rw [ae_all_iff]
    intro k
    have hmem : ∀ᵐ x ∂binClassifUnifMeasure, x ∈ Set.Icc (0 : ℝ) 1 := by
      rw [binClassifUnifMeasure_def]
      exact ae_restrict_mem measurableSet_Icc
    exact (ae_map_iff ((measurable_pi_apply k).comp hX_meas).aemeasurable
      measurableSet_Icc).mp (hmap_k k ▸ hmem)
  have h_pair_null : ∀ k₁ k₂ : Fin (n + 1), k₁ ≠ k₂ →
      ∀ᵐ ω ∂μ, X ω k₁ ≠ X ω k₂ ∧ X ω k₁ + X ω k₂ ≠ 1 := by
    intro k₁ k₂ hk
    have hX_ind : IndepFun (fun ω ↦ X ω k₁) (fun ω ↦ X ω k₂) μ :=
      (h_indep.indepFun hk).comp measurable_fst measurable_fst
    have hprod : Measure.map (fun ω ↦ (X ω k₁, X ω k₂)) μ =
        binClassifUnifMeasure.prod binClassifUnifMeasure := by
      have hm1 : AEMeasurable (fun ω ↦ X ω k₁) μ :=
        (show Measurable fun ω ↦ X ω k₁ from (measurable_pi_apply k₁).comp hX_meas).aemeasurable
      have hm2 : AEMeasurable (fun ω ↦ X ω k₂) μ :=
        (show Measurable fun ω ↦ X ω k₂ from (measurable_pi_apply k₂).comp hX_meas).aemeasurable
      rw [hX_ind.map_prod_eq_prod_map_map hm1 hm2, hmap_k k₁, hmap_k k₂]
    have h_ae_zero : ∀ {S : Set (ℝ × ℝ)}, MeasurableSet S →
        (∀ x : ℝ, binClassifUnifMeasure (Prod.mk x ⁻¹' S) = 0) →
        ∀ᵐ ω ∂μ, (X ω k₁, X ω k₂) ∉ S := by
      intro S hS_meas hsec
      have hmp : Measurable fun ω ↦ (X ω k₁, X ω k₂) :=
        ((measurable_pi_apply k₁).comp hX_meas).prodMk ((measurable_pi_apply k₂).comp hX_meas)
      have hμS : μ ((fun ω ↦ (X ω k₁, X ω k₂)) ⁻¹' S) = 0 := by
        rw [← Measure.map_apply hmp hS_meas, hprod, Measure.prod_apply hS_meas]
        simp_rw [hsec]
        simp
      exact ae_iff.mpr (by convert hμS using 2; ext ω; simp)
    have h1 : ∀ᵐ ω ∂μ, X ω k₁ ≠ X ω k₂ := by
      have hmS : MeasurableSet {p : ℝ × ℝ | p.1 = p.2} :=
        measurableSet_eq_fun measurable_fst measurable_snd
      refine (h_ae_zero hmS fun x ↦ ?_).mono fun ω hω heq ↦ hω heq
      have hpre : Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 = p.2} = {x} := by
        ext y; simp [eq_comm]
      rw [hpre, hunif_sing x]
    have h2 : ∀ᵐ ω ∂μ, X ω k₁ + X ω k₂ ≠ 1 := by
      have hmS : MeasurableSet {p : ℝ × ℝ | p.1 + p.2 = 1} :=
        measurableSet_eq_fun (measurable_fst.add measurable_snd) measurable_const
      refine (h_ae_zero hmS fun x ↦ ?_).mono fun ω hω heq ↦ hω heq
      have hpre : Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 + p.2 = 1} = {1 - x} := by
        ext y; simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_singleton_iff]
        constructor <;> intro h <;> linarith
      rw [hpre, hunif_sing (1 - x)]
    exact h1.and h2
  have h_all_pairs : ∀ᵐ ω ∂μ, ∀ k₁ k₂ : Fin (n + 1), k₁ ≠ k₂ →
      X ω k₁ ≠ X ω k₂ ∧ X ω k₁ + X ω k₂ ≠ 1 := by
    rw [ae_all_iff]; intro k₁
    rw [ae_all_iff]; intro k₂
    by_cases hk : k₁ = k₂
    · exact ae_of_all μ fun _ hne ↦ absurd hk hne
    · exact (h_pair_null k₁ k₂ hk).mono fun ω h _ ↦ h
  rw [hasNoScoreTies_iff]
  filter_upwards [h_Icc, h_all_pairs] with ω hIcc hpairs k₁ k₂ heq
  change clipBinaryScore (Y ω k₁) (X ω k₁) = clipBinaryScore (Y ω k₂) (X ω k₂) at heq
  by_contra hne
  have hk1 := hIcc k₁
  have hk2 := hIcc k₂
  have h1 : clipBinaryScore (Y ω k₁) (X ω k₁) =
      if Y ω k₁ = 0 then X ω k₁ else 1 - X ω k₁ := by
    by_cases hy : Y ω k₁ = 0
    · simp [clipBinaryScore_def, hy, max_eq_right hk1.1, min_eq_right hk1.2]
    · have hy1 : Y ω k₁ = 1 := by omega
      simp [clipBinaryScore_def, hy1, max_eq_right hk1.1, min_eq_right hk1.2]
  have h2 : clipBinaryScore (Y ω k₂) (X ω k₂) =
      if Y ω k₂ = 0 then X ω k₂ else 1 - X ω k₂ := by
    by_cases hy : Y ω k₂ = 0
    · simp [clipBinaryScore_def, hy, max_eq_right hk2.1, min_eq_right hk2.2]
    · have hy1 : Y ω k₂ = 1 := by omega
      simp [clipBinaryScore_def, hy1, max_eq_right hk2.1, min_eq_right hk2.2]
  rw [h1, h2] at heq
  have hp := hpairs k₁ k₂ hne
  by_cases hy1 : Y ω k₁ = 0 <;> by_cases hy2 : Y ω k₂ = 0
  · simp only [hy1, hy2, ↓reduceIte] at heq; exact hp.1 heq
  · simp only [hy1, hy2, ↓reduceIte] at heq; exact hp.2 (by linarith)
  · simp only [hy1, hy2, ↓reduceIte] at heq; exact hp.2 (by linarith)
  · simp only [hy1, hy2, ↓reduceIte] at heq; exact hp.1 (by linarith)

/-- Under `binClassifModelMeasure n` and `clipBinaryScore`, the event
`S_{Y_0}(X_0) = max(S_0(X_0), S_1(X_0))` has probability `1 / 2`. -/
theorem binClassifModel_prob_eq_half (n : ℕ) :
    (binClassifModelMeasure n).real {ω : Fin (n + 1) → ℝ × Fin 2 |
      clipBinaryScore (ω 0).2 (ω 0).1 =
        max (clipBinaryScore 0 (ω 0).1) (clipBinaryScore 1 (ω 0).1)} = 1 / 2 := by
  have : IsProbabilityMeasure binClassifUnifMeasure := isProbabilityMeasure_binClassifUnifMeasure
  have : IsProbabilityMeasure binClassifCoinMeasure := isProbabilityMeasure_binClassifCoinMeasure
  have : IsProbabilityMeasure (binClassifModelMeasure n) :=
    isProbabilityMeasure_binClassifModelMeasure n
  let M : Set (ℝ × Fin 2) := {p | clipBinaryScore p.2 p.1 =
    max (clipBinaryScore 0 p.1) (clipBinaryScore 1 p.1)}
  have hM_meas : MeasurableSet M :=
    measurableSet_eq_fun (measurable_score_eval clipBinaryScore_properties.1
      measurable_fst measurable_snd)
      (((clipBinaryScore_properties.1 0).comp measurable_fst).max
        ((clipBinaryScore_properties.1 1).comp measurable_fst))
  have heval := (measurePreserving_eval
    (fun _ : Fin (n + 1) ↦ binClassifUnifMeasure.prod binClassifCoinMeasure) 0).map_eq
  have hmeas_eq : binClassifModelMeasure n {ω | (ω 0) ∈ M} =
      (binClassifUnifMeasure.prod binClassifCoinMeasure) M := by
    rw [show {ω : Fin (n + 1) → ℝ × Fin 2 | ω 0 ∈ M} = (fun ω ↦ ω 0) ⁻¹' M from rfl,
      ← Measure.map_apply (measurable_pi_apply 0) hM_meas]
    change (Measure.map (Function.eval 0) (binClassifModelMeasure n)) M = _
    rw [binClassifModelMeasure_def, heval]
  have hprod_val : (binClassifUnifMeasure.prod binClassifCoinMeasure) M =
      ((1 / 2 : ℝ≥0) : ℝ≥0∞) := by
    rw [Measure.prod_apply hM_meas]
    have hae_half : ∀ᵐ x ∂binClassifUnifMeasure,
        binClassifCoinMeasure (Prod.mk x ⁻¹' M) = ((1 / 2 : ℝ≥0) : ℝ≥0∞) := by
      have hne_half : ∀ᵐ x ∂binClassifUnifMeasure, x ≠ 1 / 2 := by
        rw [ae_iff, binClassifUnifMeasure_def,
          show {a : ℝ | ¬a ≠ 1 / 2} = {(1 / 2 : ℝ)} by ext; simp,
          Measure.restrict_apply (measurableSet_singleton _)]
        exact measure_mono_null Set.inter_subset_left Real.volume_singleton
      have hIcc_x : ∀ᵐ x ∂binClassifUnifMeasure, x ∈ Set.Icc (0 : ℝ) 1 := by
        rw [binClassifUnifMeasure_def]
        exact ae_restrict_mem measurableSet_Icc
      filter_upwards [hne_half, hIcc_x] with x hne hIcc
      have hs0 : clipBinaryScore 0 x = x := by
        simp [clipBinaryScore_def, max_eq_right hIcc.1, min_eq_right hIcc.2]
      have hs1 : clipBinaryScore 1 x = 1 - x := by
        simp [clipBinaryScore_def, max_eq_right hIcc.1, min_eq_right hIcc.2]
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hpre : Prod.mk x ⁻¹' M = {1} := by
          ext y
          by_cases hy0 : y = 0
          · subst hy0
            simp only [Set.mem_preimage, M, Set.mem_ofPred_eq, hs0, hs1, Set.mem_singleton_iff]
            exact ⟨fun h ↦ by rw [max_eq_right (by linarith)] at h; linarith,
              fun h ↦ absurd h (by decide)⟩
          · have hy1 : y = 1 := by omega
            subst hy1
            simp only [Set.mem_preimage, M, Set.mem_ofPred_eq, hs0, hs1, Set.mem_singleton_iff]
            exact ⟨fun _ ↦ trivial, fun _ ↦ (max_eq_right (by linarith)).symm⟩
        rw [hpre, binClassifCoinMeasure_def]
        simp
      · have hpre : Prod.mk x ⁻¹' M = {0} := by
          ext y
          by_cases hy0 : y = 0
          · subst hy0
            simp only [Set.mem_preimage, M, Set.mem_ofPred_eq, hs0, hs1, Set.mem_singleton_iff]
            exact ⟨fun _ ↦ trivial, fun _ ↦ (max_eq_left (by linarith)).symm⟩
          · have hy1 : y = 1 := by omega
            subst hy1
            simp only [Set.mem_preimage, M, Set.mem_ofPred_eq, hs0, hs1, Set.mem_singleton_iff]
            exact ⟨fun h ↦ by rw [max_eq_left (by linarith)] at h; linarith,
              fun h ↦ absurd h (by decide)⟩
        rw [hpre, binClassifCoinMeasure_def]
        simp
    rw [lintegral_congr_ae hae_half, lintegral_const, measure_univ, mul_one]
  change (binClassifModelMeasure n).real {ω | (ω 0) ∈ M} = 1 / 2
  rw [Measure.real, hmeas_eq, hprod_val, ENNReal.coe_toReal]
  norm_num

end CanonicalModel

/-! ### 2. Counterexample to Proposition `prop:InfoSPClassif` and exact equality witness -/

section CounterexampleAndWitness

private theorem testIdx_eq {n m : ℕ} (i : Fin m) : testIdx (n := n) i = Fin.natAdd n i := rfl

private theorem calIdx_eq {n m : ℕ} (j : Fin n) : calIdx (m := m) j = Fin.castAdd m j := rfl

/-- Counterexample to the un-truncated binary non-trivial `InfoSP` exact FCR formula when
`(n + 1) * α > 1`: on `n = 3, m = 1, α = 1/2`
with i.i.d. covariates `X_j ~ Unif([0, 1])`, independent labels `Y_j ~ Unif(Fin 2)`, and score
`S _ 0 x = min 1 (max 0 x)`, `S _ 1 x = 1 - S _ 0 x`, ALL original hypotheses hold
(`S 0 x + S 1 x = 1`, `0 ≤ S k x`, `HasNoScoreTies`, `p₀ = 1/2`, `(3 + 1) * (1/2) / 1 = 2 ∈ ℤ`),
yet `selectiveFCR = 13 / 32 ≠ 15 / 32 = (1 / 2) * (1 - (1 - 1 / 2) ^ (3 + 1))`. -/
theorem prop_InfoSPClassif_counterexample :
    let μ : Measure (Fin (3 + 1) → ℝ × Fin 2) := binClassifModelMeasure 3
    let X : (Fin (3 + 1) → ℝ × Fin 2) → Fin (3 + 1) → ℝ := fun ω k ↦ (ω k).1
    let Y : (Fin (3 + 1) → ℝ × Fin 2) → Fin (3 + 1) → Fin 2 := fun ω k ↦ (ω k).2
    let S : (Fin (3 + 1) → ℝ) → Fin 2 → ℝ → ℝ := fun _ ↦ clipBinaryScore
    let α : ℝ := 1 / 2
    let p₀ : ℝ := 1 / 2
    IsProbabilityMeasure μ ∧
      (∀ x : ℝ, S (fun _ ↦ 0) 0 x + S (fun _ ↦ 0) 1 x = 1) ∧
      (∀ (k : Fin 2) (x : ℝ), 0 ≤ S (fun _ ↦ 0) k x) ∧
      HasNoScoreTies clipBinaryScore (fun k ω ↦ X ω k) (fun k ω ↦ Y ω k) μ ∧
      μ.real {ω | S (X ω) (Y ω 0) (X ω 0) = max (S (X ω) 0 (X ω 0)) (S (X ω) 1 (X ω 0))} = p₀ ∧
      (((3 + 1 : ℕ) : ℝ) * α / (1 : ℝ) = ((2 : ℤ) : ℝ)) ∧
      selectiveFCR μ
        (fun ω ↦ postProcessClassifFull (S (X ω)) (fun i ↦ X ω (testIdx (n := 3) (m := 1) i))
          (infoSPProc {C : Set (Fin 2) | C.ncard ≤ 1} (fullCalibP S (X ω) (Y ω)) α))
        (fun ω i ↦ Y ω (testIdx (n := 3) (m := 1) i)) = 13 / 32 ∧
      α * (1 - (1 - p₀) ^ (3 + 1)) = 15 / 32 ∧
      selectiveFCR μ
        (fun ω ↦ postProcessClassifFull (S (X ω)) (fun i ↦ X ω (testIdx (n := 3) (m := 1) i))
          (infoSPProc {C : Set (Fin 2) | C.ncard ≤ 1} (fullCalibP S (X ω) (Y ω)) α))
        (fun ω i ↦ Y ω (testIdx (n := 3) (m := 1) i)) ≠ α * (1 - (1 - p₀) ^ (3 + 1)) := by
  classical
  intro μ X Y S α p₀
  let ℐ : Set (Set (Fin 2)) := {C | C.ncard ≤ 1}
  have : IsProbabilityMeasure binClassifUnifMeasure := isProbabilityMeasure_binClassifUnifMeasure
  have : IsProbabilityMeasure binClassifCoinMeasure := isProbabilityMeasure_binClassifCoinMeasure
  have : IsProbabilityMeasure μ := isProbabilityMeasure_binClassifModelMeasure 3
  have hS_meas := clipBinaryScore_properties.1
  have hS_sum := clipBinaryScore_properties.2.1
  have hS_nn := clipBinaryScore_properties.2.2
  have hX_meas : Measurable X :=
    Measurable.of_eval fun k ↦ measurable_fst.comp (measurable_pi_apply k)
  have hY_meas : Measurable Y :=
    Measurable.of_eval fun k ↦ measurable_snd.comp (measurable_pi_apply k)
  have h_indep : iIndepFun (fun k ω ↦ (X ω k, Y ω k)) μ := by
    change iIndepFun (fun k ω ↦ ω k) (binClassifModelMeasure 3)
    rw [binClassifModelMeasure_def]
    exact iIndepFun_pi fun _ ↦ measurable_id.aemeasurable
  have h_ident : ∀ k l : Fin (3 + 1),
      IdentDistrib (fun ω ↦ (X ω k, Y ω k)) (fun ω ↦ (X ω l, Y ω l)) μ μ := fun k l ↦
    ⟨(measurable_pi_apply k).aemeasurable, (measurable_pi_apply l).aemeasurable, by
      change Measure.map (Function.eval k) (binClassifModelMeasure 3) =
        Measure.map (Function.eval l) (binClassifModelMeasure 3)
      rw [binClassifModelMeasure_def, (measurePreserving_eval _ k).map_eq,
        (measurePreserving_eval _ l).map_eq]⟩
  have hinj := binClassifModel_hasNoScoreTies 3
  have hp₀_eq : μ.real {ω | S (X ω) (Y ω 0) (X ω 0) =
      max (S (X ω) 0 (X ω 0)) (S (X ω) 1 (X ω 0))} = p₀ :=
    binClassifModel_prob_eq_half 3
  have h_trunc := infoSP_binaryClassif_fcr_eq_truncated_iid (n := 3) (m := 1) (by omega)
    hS_meas hS_sum hX_meas hY_meas h_indep h_ident hinj
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
  have h_fcr_eq :
      selectiveFCR μ
        (fun ω ↦ postProcessClassifFull (S (X ω)) (fun i ↦ X ω (testIdx (n := 3) (m := 1) i))
          (infoSPProc ℐ (fullCalibP S (X ω) (Y ω)) α))
        (fun ω i ↦ Y ω (testIdx (n := 3) (m := 1) i)) = 13 / 32 := by
    change selectiveFCR μ
      (fun ω ↦ postProcessClassifFull clipBinaryScore (fun i ↦ X ω (testIdx i))
        (infoSPProc ℐ (fullCalibP (fun _ ↦ clipBinaryScore) (X ω) (Y ω)) α))
      (fun ω i ↦ Y ω (testIdx i)) = 13 / 32
    rw [h_trunc]
    let f_test : (Fin (3 + 1) → ℝ × Fin 2) → ℝ := fun ω ↦
      if IsNonMinScore clipBinaryScore (X ω (testIdx (n := 3) (m := 1) 0))
          (Y ω (testIdx (n := 3) (m := 1) 0)) then (1 : ℝ) else 0
    let Ncal : (Fin (3 + 1) → ℝ × Fin 2) → ℕ := fun ω ↦
      nonMinCalCount clipBinaryScore (X ω) (Y ω)
    let f_cal : (Fin (3 + 1) → ℝ × Fin 2) → ℝ := fun ω ↦
      ((min 2 (Ncal ω + 1) : ℕ) : ℝ) / ((Ncal ω + 1 : ℕ) : ℝ)
    have h_int_eq :
        (fun ω ↦ ∑ i : Fin 1, zhaoTruncatedTerm clipBinaryScore (X ω) (Y ω) α i) =
        fun ω ↦ f_test ω * f_cal ω := by
      ext ω
      rw [Fin.sum_univ_one, zhaoTruncatedTerm_def]
      have hK1 : zhaoLeaveOneOutCount clipBinaryScore (X ω) (Y ω) α 0 = 1 := by
        have h1 := one_le_zhaoLeaveOneOutCount (n := 3) (m := 1) (by omega)
          clipBinaryScore (X ω) (Y ω) (by norm_num : (0 : ℝ) ≤ α) 0
        have h2 := zhaoLeaveOneOutCount_le (n := 3) (m := 1) clipBinaryScore (X ω) (Y ω) α 0
        omega
      have hfl2 : Nat.floor (((3 + 1 : ℕ) : ℝ) * α *
          (zhaoLeaveOneOutCount clipBinaryScore (X ω) (Y ω) α 0 : ℝ) / ((1 : ℕ) : ℝ)) = 2 := by
        rw [hK1]
        norm_num [α]
      rw [hK1] at hfl2
      rw [hK1, hfl2]
      dsimp only [f_test, f_cal, Ncal]
      split_ifs <;> simp
    rw [h_int_eq]
    let S_cal : Finset (Fin (3 + 1)) := Finset.univ.image (calIdx (n := 3) (m := 1))
    let S_test : Finset (Fin (3 + 1)) := Finset.univ.image (testIdx (n := 3) (m := 1))
    have hdisj : Disjoint S_cal S_test := Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h2
      have hval := congrArg Fin.val hi
      simp only [testIdx_eq, calIdx_eq, Fin.val_natAdd, Fin.val_castAdd] at hval
      omega
    have hXY_meas : ∀ k : Fin (3 + 1),
        Measurable fun ω : Fin (3 + 1) → ℝ × Fin 2 ↦ (X ω k, Y ω k) :=
      fun k ↦ measurable_pi_apply k
    have hindep_sets := h_indep.indepFun_finset S_test S_cal hdisj.symm hXY_meas
    have hmem_t : testIdx (n := 3) (m := 1) 0 ∈ S_test :=
      Finset.mem_image_of_mem _ (Finset.mem_univ _)
    have hmem_c : ∀ j : Fin 3, calIdx (n := 3) (m := 1) j ∈ S_cal := fun j ↦
      Finset.mem_image_of_mem _ (Finset.mem_univ j)
    let g_test : (S_test → ℝ × Fin 2) → ℝ := fun v ↦
      if IsNonMinScore clipBinaryScore (v ⟨testIdx 0, hmem_t⟩).1 (v ⟨testIdx 0, hmem_t⟩).2
        then (1 : ℝ) else 0
    let g_cal : (S_cal → ℝ × Fin 2) → ℝ := fun v ↦
      let cnt := ∑ j : Fin 3, if IsNonMinScore clipBinaryScore
        (v ⟨calIdx j, hmem_c j⟩).1 (v ⟨calIdx j, hmem_c j⟩).2 then (1 : ℕ) else 0
      ((min 2 (cnt + 1) : ℕ) : ℝ) / ((cnt + 1 : ℕ) : ℝ)
    have hg_test_meas : Measurable g_test := Measurable.ite
      (measurable_isNonMinScore_fin2 hS_meas
        (measurable_fst.comp (measurable_pi_apply (⟨testIdx 0, hmem_t⟩ : S_test)))
        (measurable_snd.comp (measurable_pi_apply (⟨testIdx 0, hmem_t⟩ : S_test))))
      measurable_const measurable_const
    have hg_cal_meas : Measurable g_cal := by
      have hcnt : Measurable fun v : S_cal → ℝ × Fin 2 ↦
          ∑ j : Fin 3, if IsNonMinScore clipBinaryScore
            (v ⟨calIdx j, hmem_c j⟩).1 (v ⟨calIdx j, hmem_c j⟩).2 then (1 : ℕ) else 0 :=
        Finset.measurable_fun_sum _ fun j _ ↦ Measurable.ite
          (measurable_isNonMinScore_fin2 hS_meas
            (measurable_fst.comp (measurable_pi_apply (⟨calIdx j, hmem_c j⟩ : S_cal)))
            (measurable_snd.comp (measurable_pi_apply (⟨calIdx j, hmem_c j⟩ : S_cal))))
          measurable_const measurable_const
      exact (Measurable.of_discrete (f := fun cnt : ℕ ↦
        ((min 2 (cnt + 1) : ℕ) : ℝ) / ((cnt + 1 : ℕ) : ℝ))).comp hcnt
    have hcomp_t : f_test = g_test ∘ (fun ω (idx : S_test) ↦ (X ω idx.1, Y ω idx.1)) := rfl
    have hcomp_c : f_cal = g_cal ∘ (fun ω (idx : S_cal) ↦ (X ω idx.1, Y ω idx.1)) := by
      funext ω; dsimp only [f_cal, g_cal, Ncal]
      rw [nonMinCalCount_def, Finset.card_filter]; congr 2
    have hind_rv : IndepFun f_test f_cal μ := by
      rw [hcomp_t, hcomp_c]
      exact hindep_sets.comp hg_test_meas hg_cal_meas
    have hf_test_meas : Measurable f_test := by
      rw [hcomp_t]; exact hg_test_meas.comp (Measurable.of_eval fun idx ↦ hXY_meas idx.1)
    have hf_cal_meas : Measurable f_cal := by
      rw [hcomp_c]; exact hg_cal_meas.comp (Measurable.of_eval fun idx ↦ hXY_meas idx.1)
    rw [hind_rv.integral_fun_mul_eq_mul_integral hf_test_meas.aestronglyMeasurable
      hf_cal_meas.aestronglyMeasurable]
    have h_ne := ae_binaryScore_zero_ne_one_of_hasNoScoreTies (n := 3) (m := 1) (by omega)
      hS_meas hS_sum h_indep h_ident hinj
    have hp_k : ∀ k : Fin (3 + 1),
        μ.real {ω | IsNonMinScore clipBinaryScore (X ω k) (Y ω k)} = 1 / 2 := by
      intro k
      have h_ae_k : {ω | IsNonMinScore clipBinaryScore (X ω k) (Y ω k)} =ᵐ[μ]
          {ω | clipBinaryScore (Y ω k) (X ω k) =
            max (clipBinaryScore 0 (X ω k)) (clipBinaryScore 1 (X ω k))} := by
        filter_upwards [h_ne] with ω hω
        exact isNonMinScore_fin2_iff_eq_max clipBinaryScore (hω k) (Y ω k)
      rw [measureReal_congr h_ae_k]
      let M : Set (ℝ × Fin 2) := {p | clipBinaryScore p.2 p.1 =
        max (clipBinaryScore 0 p.1) (clipBinaryScore 1 p.1)}
      have hM_meas : MeasurableSet M :=
        measurableSet_eq_fun (measurable_score_eval hS_meas measurable_fst measurable_snd)
          (((hS_meas 0).comp measurable_fst).max ((hS_meas 1).comp measurable_fst))
      have hid := (h_ident k 0).measure_mem_eq hM_meas
      change μ.real ((fun ω ↦ (X ω k, Y ω k)) ⁻¹' M) = 1 / 2
      rw [Measure.real, hid, ← Measure.real]
      exact hp₀_eq
    have htest_val : ∫ ω, f_test ω ∂μ = 1 / 2 := by
      have h_ind : f_test = {ω | IsNonMinScore clipBinaryScore
          (X ω (testIdx (n := 3) (m := 1) 0)) (Y ω (testIdx (n := 3) (m := 1) 0))}.indicator
          (fun _ ↦ (1 : ℝ)) := by
        ext ω; simp [f_test, Set.indicator_apply]
      have hms : MeasurableSet {ω | IsNonMinScore clipBinaryScore
          (X ω (testIdx (n := 3) (m := 1) 0)) (Y ω (testIdx (n := 3) (m := 1) 0))} :=
        measurable_isNonMinScore_fin2 hS_meas
          ((measurable_pi_apply _).comp hX_meas) ((measurable_pi_apply _).comp hY_meas)
      rw [h_ind, integral_indicator hms, setIntegral_const, smul_eq_mul, mul_one,
        hp_k (testIdx (n := 3) (m := 1) 0)]
    let pHalf : unitInterval := ⟨1 / 2, by norm_num⟩
    have hlaw : HasLaw Ncal (ProbabilityTheory.binomial 3 pHalf) μ :=
      hasLaw_nonMinCalCount_binomial hS_meas hX_meas hY_meas h_indep pHalf
        fun j ↦ hp_k (calIdx (n := 3) (m := 1) j)
    have hcal_val : ∫ ω, f_cal ω ∂μ = 13 / 16 := by
      have hcomp := hlaw.integral_comp
        (f := fun k : ℕ ↦ ((min 2 (k + 1) : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ))
        (Measurable.of_discrete.aestronglyMeasurable)
      change ∫ ω, f_cal ω ∂μ = _ at hcomp
      rw [hcomp, ProbabilityTheory.integral_binomial]
      have hIic : (Finset.Iic 3 : Finset ℕ) = {0, 1, 2, 3} := by decide
      rw [hIic]
      norm_num [pHalf, Finset.sum_insert, Finset.sum_singleton]
    rw [htest_val, hcal_val]
    norm_num
  have hrhs_val : α * (1 - (1 - p₀) ^ (3 + 1)) = 15 / 32 := by
    norm_num [α, p₀]
  refine ⟨inferInstance, hS_sum, hS_nn, hinj, hp₀_eq, by norm_num [α], h_fcr_eq, hrhs_val, ?_⟩
  rw [h_fcr_eq, hrhs_val]
  norm_num

/-- Concrete positive non-vacuity witness on `n = 1, m = 1, α = 1 / 2` verifying the sharp
repaired exact equality `infoSP_binaryClassif_fcr_eq_of_mul_le_one` (`(1 + 1) * (1 / 2) = 1 ≤ 1`,
`p₀ = 1 / 2`, giving exact `selectiveFCR = 3 / 8`). -/
theorem binary_classif_exact_fcr_nonvacuous :
    let μ : Measure (Fin (1 + 1) → ℝ × Fin 2) := binClassifModelMeasure 1
    let X : (Fin (1 + 1) → ℝ × Fin 2) → Fin (1 + 1) → ℝ := fun ω k ↦ (ω k).1
    let Y : (Fin (1 + 1) → ℝ × Fin 2) → Fin (1 + 1) → Fin 2 := fun ω k ↦ (ω k).2
    let S : (Fin (1 + 1) → ℝ) → Fin 2 → ℝ → ℝ := fun _ ↦ clipBinaryScore
    let α : ℝ := 1 / 2
    let p₀ : ℝ := 1 / 2
    IsProbabilityMeasure μ ∧
      (∀ x : ℝ, S (fun _ ↦ 0) 0 x + S (fun _ ↦ 0) 1 x = 1) ∧
      (∀ (k : Fin 2) (x : ℝ), 0 ≤ S (fun _ ↦ 0) k x) ∧
      HasNoScoreTies clipBinaryScore (fun k ω ↦ X ω k) (fun k ω ↦ Y ω k) μ ∧
      μ.real {ω | S (X ω) (Y ω 0) (X ω 0) = max (S (X ω) 0 (X ω 0)) (S (X ω) 1 (X ω 0))} = p₀ ∧
      (((1 + 1 : ℕ) : ℝ) * α / (1 : ℝ) = ((1 : ℤ) : ℝ)) ∧
      ((1 + 1 : ℕ) : ℝ) * α ≤ 1 ∧
      selectiveFCR μ
        (fun ω ↦ postProcessClassifFull (S (X ω)) (fun i ↦ X ω (testIdx (n := 1) (m := 1) i))
          (infoSPProc {C : Set (Fin 2) | C.ncard ≤ 1} (fullCalibP S (X ω) (Y ω)) α))
        (fun ω i ↦ Y ω (testIdx (n := 1) (m := 1) i)) = α * (1 - (1 - p₀) ^ (1 + 1)) ∧
      selectiveFCR μ
        (fun ω ↦ postProcessClassifFull (S (X ω)) (fun i ↦ X ω (testIdx (n := 1) (m := 1) i))
          (infoSPProc {C : Set (Fin 2) | C.ncard ≤ 1} (fullCalibP S (X ω) (Y ω)) α))
        (fun ω i ↦ Y ω (testIdx (n := 1) (m := 1) i)) = 3 / 8 := by
  intro μ X Y S α p₀
  have : IsProbabilityMeasure binClassifUnifMeasure := isProbabilityMeasure_binClassifUnifMeasure
  have : IsProbabilityMeasure binClassifCoinMeasure := isProbabilityMeasure_binClassifCoinMeasure
  have : IsProbabilityMeasure μ := isProbabilityMeasure_binClassifModelMeasure 1
  have hS_meas := clipBinaryScore_properties.1
  have hS_sum := clipBinaryScore_properties.2.1
  have hS_nn := clipBinaryScore_properties.2.2
  have hX_meas : Measurable X :=
    Measurable.of_eval fun k ↦ measurable_fst.comp (measurable_pi_apply k)
  have hY_meas : Measurable Y :=
    Measurable.of_eval fun k ↦ measurable_snd.comp (measurable_pi_apply k)
  have h_indep : iIndepFun (fun k ω ↦ (X ω k, Y ω k)) μ := by
    change iIndepFun (fun k ω ↦ ω k) (binClassifModelMeasure 1)
    rw [binClassifModelMeasure_def]
    exact iIndepFun_pi fun _ ↦ measurable_id.aemeasurable
  have h_ident : ∀ k l : Fin (1 + 1),
      IdentDistrib (fun ω ↦ (X ω k, Y ω k)) (fun ω ↦ (X ω l, Y ω l)) μ μ := fun k l ↦
    ⟨(measurable_pi_apply k).aemeasurable, (measurable_pi_apply l).aemeasurable, by
      change Measure.map (Function.eval k) (binClassifModelMeasure 1) =
        Measure.map (Function.eval l) (binClassifModelMeasure 1)
      rw [binClassifModelMeasure_def, (measurePreserving_eval _ k).map_eq,
        (measurePreserving_eval _ l).map_eq]⟩
  have hinj := binClassifModel_hasNoScoreTies 1
  have hp₀_eq : μ.real {ω | S (X ω) (Y ω 0) (X ω 0) =
      max (S (X ω) 0 (X ω 0)) (S (X ω) 1 (X ω 0))} = p₀ :=
    binClassifModel_prob_eq_half 1
  have h_eq := infoSP_binaryClassif_fcr_eq_of_mul_le_one (n := 1) (m := 1) (by omega)
    hS_meas hS_sum hX_meas hY_meas h_indep h_ident hinj
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
    ⟨1, by norm_num [α]⟩ (by norm_num [α]) hp₀_eq
  have h_val : α * (1 - (1 - p₀) ^ (1 + 1)) = 3 / 8 := by norm_num [α, p₀]
  refine ⟨inferInstance, hS_sum, hS_nn, hinj, hp₀_eq, by norm_num [α], by norm_num [α], h_eq, ?_⟩
  exact h_eq.trans h_val

end CounterexampleAndWitness

end Papers.arxiv_2403_12295
