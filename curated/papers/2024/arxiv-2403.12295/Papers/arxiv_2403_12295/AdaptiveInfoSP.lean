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
public import Papers.arxiv_2403_12295.GeneralFCR

import Mathlib.Probability.Independence.Integration

/-!
# Adaptive (Weighted) Class-Calibrated Conformal p-Values and Adapt-InfoSP

Formalizes Section D (`\label{SM-sec:adaptproc}`, `\eqref{adaptpvalues}`,
`Proposition \label{mainthm0caladaptive}`) and Section F.3 (`\label{proofmainthm0caladaptive}`)
of Gazin, Heller, Marandon, and Roquain,
*Selecting informative conformal prediction sets with false coverage rate control*
(`arXiv:2403.12295v2`, `GHRM24_Rev.tex`).

## Main declarations

- **Class proportion estimators & weighted class-calibrated $p$-values**:
  `calibClassPropEst`, `calibClassPropEst_pos`,
  `calibClassPropEst_le_one`, `calibClassPropEst_mem_Icc`,
  `storeyClassPropEst`, `storeyClassPropEst_pos`,
  `weightedClassCalibPValue`, `weightedClassCalibPValue_of_pos`,
  `weightedClassCalibPValue_of_nonpos`, `weightedClassCalibPValue_mono`,
  `adaptCalibP`, `adaptInfoSPProc`,
  `adaptInfoSPProc_isInformative`.
- **Class-conditional FCR bound for `Adapt-InfoSP`**:
  `measurable_selectiveFCP_adaptInfoSPProc`,
  `integrable_selectiveFCP_adaptInfoSPProc`,
  `adaptInfoSP_classCond_fcr_le`,
  `adaptInfoSP_postProcessClassif_classCond_fcr_le`.
- **i.i.d. FCR control for `Adapt-InfoSP`**:
  `isClassExchangeable_cond_of_isExchangeable`,
  `hasLaw_card_filter_calIdx_binomial`,
  `adaptInfoSP_iid_fcr_le`,
  `adaptInfoSP_postProcessClassif_iid_fcr_le`.
- **Non-vacuity witness**: `adapt_infoSP_nonvacuous`.

## Source correspondence

From `GHRM24_Rev.tex`:
- `\label{SM-sec:adaptproc}`, `\eqref{adaptpvalues}`: `calibClassPropEst`, `storeyClassPropEst`,
  `weightedClassCalibPValue`, `adaptCalibP`, `adaptInfoSPProc`, `adaptInfoSPProc_isInformative`.
- `\label{mainthm0caladaptive}` (i), `\eqref{equ-boundadapt}`, `\label{proofmainthm0caladaptive}`:
  `adaptInfoSP_classCond_fcr_le`, `adaptInfoSP_postProcessClassif_classCond_fcr_le`.
- `\label{mainthm0caladaptive}` (ii), `\label{proofmainthm0caladaptive}`:
  `isClassExchangeable_cond_of_isExchangeable`, `hasLaw_card_filter_calIdx_binomial`,
  `adaptInfoSP_iid_fcr_le`, `adaptInfoSP_postProcessClassif_iid_fcr_le`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped Finset ENNReal NNReal

namespace Papers.arxiv_2403_12295

open Statistics

/-! ### 1. Class proportion estimators, weighted class-calibrated p-values, and Adapt-InfoSP -/

section AdaptivePValues

/-- Calibration-based class proportion estimator:
`((1 + #{j : Fin n | Ycal j = y}) : ℝ) / (n + 1)`. -/
noncomputable def calibClassPropEst {n : ℕ} {𝒴 : Type*} (Ycal : Fin n → 𝒴) (y : 𝒴) : ℝ := by
  classical
  exact ((1 + #(Finset.univ.filter fun j : Fin n ↦ Ycal j = y) : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)

/-- Definitional equality for `calibClassPropEst`. -/
theorem calibClassPropEst_def {n : ℕ} {𝒴 : Type*} (Ycal : Fin n → 𝒴) (y : 𝒴) :
    calibClassPropEst Ycal y =
      ((1 + #(@Finset.filter (Fin n) (fun j : Fin n ↦ Ycal j = y) (Classical.decPred _)
        Finset.univ) : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) := by
  classical
  unfold calibClassPropEst
  congr! 2

/-- Evaluation of `calibClassPropEst` using an arbitrary `[DecidableEq 𝒴]` instance. -/
theorem calibClassPropEst_eq {n : ℕ} {𝒴 : Type*} [DecidableEq 𝒴] (Ycal : Fin n → 𝒴) (y : 𝒴) :
    calibClassPropEst Ycal y =
      ((1 + #(Finset.univ.filter fun j : Fin n ↦ Ycal j = y) : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) := by
  rw [calibClassPropEst_def]
  congr 4
  ext j
  simp

/-- Positivity of `calibClassPropEst`. -/
theorem calibClassPropEst_pos {n : ℕ} {𝒴 : Type*} (Ycal : Fin n → 𝒴) (y : 𝒴) :
    0 < calibClassPropEst Ycal y := by
  rw [calibClassPropEst_def]
  positivity

/-- Upper bound `calibClassPropEst Ycal y ≤ 1`. -/
theorem calibClassPropEst_le_one {n : ℕ} {𝒴 : Type*} (Ycal : Fin n → 𝒴) (y : 𝒴) :
    calibClassPropEst Ycal y ≤ 1 := by
  classical
  rw [calibClassPropEst_eq, div_le_one (by positivity)]
  norm_cast
  have hle : #(Finset.univ.filter fun j : Fin n ↦ Ycal j = y) ≤ n := by
    simpa using Finset.card_filter_le Finset.univ (fun j : Fin n ↦ Ycal j = y)
  omega

/-- `calibClassPropEst` takes values in `[0, 1]`. -/
theorem calibClassPropEst_mem_Icc {n : ℕ} {𝒴 : Type*} (Ycal : Fin n → 𝒴) (y : 𝒴) :
    calibClassPropEst Ycal y ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨(calibClassPropEst_pos Ycal y).le, calibClassPropEst_le_one Ycal y⟩

/-- Storey-`λ` class proportion estimator:
`((1 + #{i : Fin m | lam < p i}) : ℝ) / (m * (1 - lam))`. -/
noncomputable def storeyClassPropEst {m : ℕ} (p : Fin m → ℝ) (lam : ℝ) : ℝ := by
  classical
  exact ((1 + #(Finset.univ.filter fun i : Fin m ↦ lam < p i) : ℕ) : ℝ) /
    ((m : ℝ) * (1 - lam))

/-- Definitional equality for `storeyClassPropEst`. -/
theorem storeyClassPropEst_def {m : ℕ} (p : Fin m → ℝ) (lam : ℝ) :
    storeyClassPropEst p lam =
      ((1 + #(@Finset.filter (Fin m) (fun i : Fin m ↦ lam < p i) (Classical.decPred _)
        Finset.univ) : ℕ) : ℝ) / ((m : ℝ) * (1 - lam)) := by
  classical
  unfold storeyClassPropEst
  congr! 2

/-- Positivity of `storeyClassPropEst` when `0 < m` and `lam < 1`. -/
theorem storeyClassPropEst_pos {m : ℕ} (hm : 0 < m) (p : Fin m → ℝ) {lam : ℝ} (hlam : lam < 1) :
    0 < storeyClassPropEst p lam := by
  rw [storeyClassPropEst_def]
  have hden : 0 < (m : ℝ) * (1 - lam) := mul_pos (Nat.cast_pos.mpr hm) (sub_pos.mpr hlam)
  positivity

/-- Weighted class-calibrated `p`-value: `(piHat y / w y) * p y` when `0 < w y`, and `1` when
`w y ≤ 0` so zero-weight classes are never excluded at any threshold `< 1`. -/
noncomputable def weightedClassCalibPValue {𝒴 : Type*} (piHat w p : 𝒴 → ℝ) (y : 𝒴) : ℝ :=
  if 0 < w y then (piHat y / w y) * p y else 1

/-- Definitional equality for `weightedClassCalibPValue`. -/
theorem weightedClassCalibPValue_def {𝒴 : Type*} (piHat w p : 𝒴 → ℝ) (y : 𝒴) :
    weightedClassCalibPValue piHat w p y = if 0 < w y then (piHat y / w y) * p y else 1 := rfl

/-- When `0 < w y`, `weightedClassCalibPValue` equals `(piHat y / w y) * p y` verbatim. -/
theorem weightedClassCalibPValue_of_pos {𝒴 : Type*} (piHat w p : 𝒴 → ℝ) {y : 𝒴}
    (hw : 0 < w y) :
    weightedClassCalibPValue piHat w p y = (piHat y / w y) * p y := by
  simp [weightedClassCalibPValue_def, hw]

/-- When `w y ≤ 0`, `weightedClassCalibPValue` equals `1`. -/
theorem weightedClassCalibPValue_of_nonpos {𝒴 : Type*} (piHat w p : 𝒴 → ℝ) {y : 𝒴}
    (hw : w y ≤ 0) :
    weightedClassCalibPValue piHat w p y = 1 := by
  simp [weightedClassCalibPValue_def, not_lt.mpr hw]

/-- Nonnegativity of `weightedClassCalibPValue` when `0 ≤ piHat y` and `0 ≤ p y`. -/
theorem weightedClassCalibPValue_nonneg {𝒴 : Type*} {piHat w p : 𝒴 → ℝ} {y : 𝒴}
    (hpi : 0 ≤ piHat y) (hp : 0 ≤ p y) :
    0 ≤ weightedClassCalibPValue piHat w p y := by
  rw [weightedClassCalibPValue_def]
  split_ifs with hw
  · exact mul_nonneg (div_nonneg hpi hw.le) hp
  · exact zero_le_one

/-- Monotonicity of `weightedClassCalibPValue` in the base `p`-value when `0 ≤ piHat y`. -/
theorem weightedClassCalibPValue_mono {𝒴 : Type*} {piHat w p₁ p₂ : 𝒴 → ℝ} {y : 𝒴}
    (hpi : 0 ≤ piHat y) (hp : p₁ y ≤ p₂ y) :
    weightedClassCalibPValue piHat w p₁ y ≤ weightedClassCalibPValue piHat w p₂ y := by
  rw [weightedClassCalibPValue_def, weightedClassCalibPValue_def]
  split_ifs with hw
  · exact mul_le_mul_of_nonneg_left hp (div_nonneg hpi hw.le)
  · exact le_rfl

/-- Calibration-weighted adaptive class-calibrated conformal `p`-value at test point `i` and
candidate label `y`. -/
noncomputable def adaptCalibP {n m : ℕ} {𝒳 𝒴 : Type*}
    (S : (Fin (n + m) → 𝒳) → 𝒴 → 𝒳 → ℝ) (X : Fin (n + m) → 𝒳) (Y : Fin (n + m) → 𝒴)
    (w : 𝒴 → ℝ) (i : Fin m) (y : 𝒴) : ℝ :=
  weightedClassCalibPValue (calibClassPropEst fun j : Fin n ↦ Y (calIdx j)) w
    (classCalibP S X Y i) y

/-- Definitional equality for `adaptCalibP`. -/
theorem adaptCalibP_def {n m : ℕ} {𝒳 𝒴 : Type*}
    (S : (Fin (n + m) → 𝒳) → 𝒴 → 𝒳 → ℝ) (X : Fin (n + m) → 𝒳) (Y : Fin (n + m) → 𝒴)
    (w : 𝒴 → ℝ) (i : Fin m) (y : 𝒴) :
    adaptCalibP S X Y w i y =
      weightedClassCalibPValue (calibClassPropEst fun j : Fin n ↦ Y (calIdx j)) w
        (classCalibP S X Y i) y := rfl

/-- Nonnegativity of `adaptCalibP`. -/
theorem adaptCalibP_nonneg {n m : ℕ} {𝒳 𝒴 : Type*}
    (S : (Fin (n + m) → 𝒳) → 𝒴 → 𝒳 → ℝ) (X : Fin (n + m) → 𝒳) (Y : Fin (n + m) → 𝒴)
    (w : 𝒴 → ℝ) (i : Fin m) (y : 𝒴) :
    0 ≤ adaptCalibP S X Y w i y :=
  weightedClassCalibPValue_nonneg (calibClassPropEst_pos _ _).le
    (classCalibratedPValue_pos _ _ _ _ _).le

/-- Measurability of `ω ↦ adaptCalibP S (X ω) Y w i y` for deterministic labels `Y`. -/
theorem measurable_adaptCalibP {n m : ℕ} {Ω 𝒳 𝒴 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    (S : (Fin (n + m) → 𝒳) → 𝒴 → 𝒳 → ℝ)
    (hS_meas : ∀ y : 𝒴, Measurable fun p : (Fin (n + m) → 𝒳) × 𝒳 ↦ S p.1 y p.2)
    (X : Ω → Fin (n + m) → 𝒳) (hX_meas : Measurable X) (Y : Fin (n + m) → 𝒴)
    (w : 𝒴 → ℝ) (i : Fin m) (y : 𝒴) :
    Measurable fun ω ↦ adaptCalibP S (X ω) Y w i y := by
  simp_rw [adaptCalibP_def, weightedClassCalibPValue_def]
  by_cases hw : 0 < w y
  · simp only [hw, ↓reduceIte]
    exact measurable_const.mul (measurable_classCalibP S X Y hS_meas hX_meas i y)
  · simp only [hw, ↓reduceIte]
    exact measurable_const

/-- `Adapt-InfoSP` selective prediction procedure applying `infoSPProc` to the calibration-weighted
adaptive class-calibrated conformal `p`-values `adaptCalibP`. -/
noncomputable def adaptInfoSPProc {n m : ℕ} {𝒳 𝒴 : Type*} (ℐ : Set (Set 𝒴))
    (S : (Fin (n + m) → 𝒳) → 𝒴 → 𝒳 → ℝ) (X : Fin (n + m) → 𝒳) (Y : Fin (n + m) → 𝒴)
    (w : 𝒴 → ℝ) (α : ℝ) : SelectivePredSet (Fin m) 𝒴 :=
  infoSPProc ℐ (adaptCalibP S X Y w) α

/-- Definitional equality for `adaptInfoSPProc`. -/
theorem adaptInfoSPProc_def {n m : ℕ} {𝒳 𝒴 : Type*} (ℐ : Set (Set 𝒴))
    (S : (Fin (n + m) → 𝒳) → 𝒴 → 𝒳 → ℝ) (X : Fin (n + m) → 𝒳) (Y : Fin (n + m) → 𝒴)
    (w : 𝒴 → ℝ) (α : ℝ) :
    adaptInfoSPProc ℐ S X Y w α = infoSPProc ℐ (adaptCalibP S X Y w) α := rfl

/-- On a finite label space `𝒴`, `adaptInfoSPProc` is `ℐ`-informative whenever `0 < α < 1` and
`IsDownwardClosed ℐ`. -/
theorem adaptInfoSPProc_isInformative {n m : ℕ} {𝒳 𝒴 : Type*} [Finite 𝒴] (ℐ : Set (Set 𝒴))
    (S : (Fin (n + m) → 𝒳) → 𝒴 → 𝒳 → ℝ) (X : Fin (n + m) → 𝒳) (Y : Fin (n + m) → 𝒴)
    (w : 𝒴 → ℝ) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hdown : IsDownwardClosed ℐ) :
    (adaptInfoSPProc ℐ S X Y w α).IsInformative ℐ :=
  infoSPProc_isInformative ℐ (adaptCalibP S X Y w) hα0 hα1 hdown
    fun _ ↦ isRightContInformativeAt_of_finite ℐ _

end AdaptivePValues

/-! ### 2. Class-conditional FCR bound for Adapt-InfoSP -/

section ClassConditionalFCR

private theorem stepUpLeaveOneOutCount_anti_pvalues {ι : Type*} [Fintype ι] [DecidableEq ι]
    (τ : ℕ → ℝ) (i : ι) {q₁ q₂ : ι → ℝ} (hq : ∀ j ≠ i, q₁ j ≤ q₂ j) :
    stepUpLeaveOneOutCount τ q₂ i ≤ stepUpLeaveOneOutCount τ q₁ i := by
  classical
  refine le_stepUpLeaveOneOutCount_of_le τ q₁ i (one_le_stepUpLeaveOneOutCount τ q₂ i)
    (stepUpLeaveOneOutCount_le_card τ q₂ i) ?_
  refine (stepUpLeaveOneOutCount_le_one_add_card_filter τ q₂ i).trans ?_
  refine Nat.add_le_add_left (Finset.card_le_card fun j hj ↦ ?_) 1
  simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true] at hj ⊢
  exact ⟨hj.1, (hq j hj.1).trans hj.2⟩

private theorem classCalibEmb_apply_label {n m : ℕ} {𝒴 : Type*} (Y : Fin (n + m) → 𝒴) (i : Fin m)
    (k : Fin (classCalibCard Y i + 1)) :
    Y (classCalibEmb Y i k) = Y (Fin.natAdd n i) := by
  classical
  induction k using Fin.lastCases with
  | last =>
    change Y (Fin.lastCases (Fin.natAdd n i) _ (Fin.last _)) = Y (Fin.natAdd n i)
    rw [Fin.lastCases_last]
  | cast l =>
    change Y (Fin.lastCases (Fin.natAdd n i)
      (fun r ↦ Fin.castAdd m ((classCalibSet Y i).equivFin.symm r).1) (Fin.castSucc l)) =
        Y (Fin.natAdd n i)
    rw [Fin.lastCases_castSucc]
    have hmem : ((classCalibSet Y i).equivFin.symm l).1 ∈
        @Finset.filter (Fin n) (fun j : Fin n ↦ Y (Fin.castAdd m j) = Y (Fin.natAdd n i))
          (Classical.decPred _) Finset.univ :=
      ((classCalibSet Y i).equivFin.symm l).2
    exact (Finset.mem_filter.mp hmem).2

private theorem classCalibScores_injective_of_all_inj {n m : ℕ} {𝒳 𝒴 : Type*}
    (S : (Fin (n + m) → 𝒳) → 𝒴 → 𝒳 → ℝ) (X : Fin (n + m) → 𝒳) (Y : Fin (n + m) → 𝒴)
    (hinj : Function.Injective fun k : Fin (n + m) ↦ S X (Y k) (X k)) (i : Fin m) :
    Function.Injective (classCalibScores S X Y i) := by
  intro k₁ k₂ heq
  apply (classCalibEmb Y i).injective
  apply hinj
  dsimp only
  have h1 : S X (Y (classCalibEmb Y i k₁)) (X (classCalibEmb Y i k₁)) =
      classCalibScores S X Y i k₁ := by
    change S X (Y (classCalibEmb Y i k₁)) (X (classCalibEmb Y i k₁)) =
      S X (Y (Fin.natAdd n i)) (X (classCalibEmb Y i k₁))
    rw [classCalibEmb_apply_label Y i k₁]
  have h2 : S X (Y (classCalibEmb Y i k₂)) (X (classCalibEmb Y i k₂)) =
      classCalibScores S X Y i k₂ := by
    change S X (Y (classCalibEmb Y i k₂)) (X (classCalibEmb Y i k₂)) =
      S X (Y (Fin.natAdd n i)) (X (classCalibEmb Y i k₂))
    rw [classCalibEmb_apply_label Y i k₂]
  rw [h1, h2, heq]

private theorem measurable_classCalibPsi_at {n m : ℕ} {𝒴 : Type*} (Y : Fin (n + m) → 𝒴)
    (i : Fin m) (u₀ : ℝ) {j : Fin m} (hj : j ≠ i) (y : 𝒴) :
    Measurable fun w : ClassCalibCondSpace Y i ↦ classCalibPsi Y i u₀ w j y := by
  classical
  by_cases hy : y = Y (Fin.natAdd n i)
  · have h_eq : (fun w : ClassCalibCondSpace Y i ↦ classCalibPsi Y i u₀ w j y) =
        fun w ↦ conformalRankTerm w.1 u₀ (w.2.1 ⟨j, hj⟩) := by
      funext w
      change (if h1 : j = i then u₀
        else if h2 : y = Y (Fin.natAdd n i) then conformalRankTerm w.1 u₀ (w.2.1 ⟨j, h1⟩)
        else w.2.2 ⟨j, h1⟩ ⟨y, h2⟩) = _
      simp only [hj, hy, ↓reduceDIte]
    rw [h_eq]
    have hs : Measurable fun w : ClassCalibCondSpace Y i ↦ w.2.1 ⟨j, hj⟩ :=
      (measurable_pi_apply (⟨j, hj⟩ : {l : Fin m // l ≠ i})).comp
        (measurable_fst.comp measurable_snd)
    exact measurable_conformalRankTerm measurable_fst hs u₀
  · have h_eq : (fun w : ClassCalibCondSpace Y i ↦ classCalibPsi Y i u₀ w j y) =
        fun w ↦ w.2.2 ⟨j, hj⟩ ⟨y, hy⟩ := by
      funext w
      change (if h1 : j = i then u₀
        else if h2 : y = Y (Fin.natAdd n i) then conformalRankTerm w.1 u₀ (w.2.1 ⟨j, h1⟩)
        else w.2.2 ⟨j, h1⟩ ⟨y, h2⟩) = _
      simp only [hj, hy, ↓reduceDIte]
    rw [h_eq]
    exact (measurable_pi_apply (⟨y, hy⟩ : {y' : 𝒴 // y' ≠ Y (Fin.natAdd n i)})).comp
      ((measurable_pi_apply (⟨j, hj⟩ : {l : Fin m // l ≠ i})).comp
        (measurable_snd.comp measurable_snd))

/-- Measurability of the selective FCP of `adaptInfoSPProc` for deterministic labels `Y` on a
finite label space `𝒴`. -/
theorem measurable_selectiveFCP_adaptInfoSPProc {n m : ℕ} {Ω 𝒳 𝒴 : Type*} [Finite 𝒴]
    [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    (S : (Fin (n + m) → 𝒳) → 𝒴 → 𝒳 → ℝ)
    (hS_meas : ∀ y : 𝒴, Measurable fun p : (Fin (n + m) → 𝒳) × 𝒳 ↦ S p.1 y p.2)
    (X : Ω → Fin (n + m) → 𝒳) (hX_meas : Measurable X) (Y : Fin (n + m) → 𝒴)
    (ℐ : Set (Set 𝒴)) (hdown : IsDownwardClosed ℐ) (w : 𝒴 → ℝ) (α : ℝ) :
    Measurable fun ω ↦
      selectiveFCP (adaptInfoSPProc ℐ S (X ω) Y w α) (fun i ↦ Y (testIdx i)) := by
  classical
  let pA : Ω → Fin m → 𝒴 → ℝ := fun ω ↦ adaptCalibP S (X ω) Y w
  let qA : Fin m → Ω → ℝ := fun i ω ↦ adjustedPValue ℐ (pA ω i)
  have hqA_meas : ∀ i : Fin m, Measurable (qA i) := fun i ↦
    measurable_adjustedPValue_of_finite ℐ hdown fun y ↦
      measurable_adaptCalibP S hS_meas X hX_meas Y w i y
  let sel : Ω → Finset (Fin m) := fun ω ↦ infoSPSelection ℐ (pA ω) α
  have hsel_meas : Measurable sel := measurable_bhRejectionSet α hqA_meas
  let thr : Ω → ℝ := fun ω ↦ infoSPThreshold ℐ (pA ω) α
  have hthr_meas : Measurable thr := by
    have hcard : Measurable fun ω ↦ (#(sel ω) : ℝ) :=
      (Measurable.of_discrete (f := fun T : Finset (Fin m) ↦ (#T : ℝ))).comp hsel_meas
    exact (measurable_const.mul hcard).div_const _
  have h_eq : (fun ω ↦ selectiveFCP (adaptInfoSPProc ℐ S (X ω) Y w α) (fun i ↦ Y (testIdx i))) =
      fun ω ↦
        (∑ i : Fin m,
          if i ∈ sel ω ∧ pA ω i (Y (testIdx i)) ≤ thr ω then (1 : ℝ) else 0) /
          ((max 1 #(sel ω) : ℕ) : ℝ) := by
    ext ω
    rw [selectiveFCP_def, adaptInfoSPProc_def, infoSPProc_sel]
    congr 1
    have hcard :
        #(@Finset.filter (Fin m)
          (fun i ↦ Y (testIdx i) ∉ (infoSPProc ℐ (pA ω) α).pred i)
          (Classical.decPred _) (sel ω)) =
        ∑ i : Fin m, if i ∈ sel ω ∧ pA ω i (Y (testIdx i)) ≤ thr ω then (1 : ℕ) else 0 := by
      rw [Finset.card_filter]
      symm
      rw [← Finset.sum_subset (Finset.subset_univ (sel ω))]
      · refine Finset.sum_congr rfl fun i hi ↦ ?_
        simp [infoSPProc_pred, mem_conformalPredSet_iff, not_lt, hi, thr]
      · intro i _ hi
        simp [hi]
    rw [hcard]
    push_cast
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> simp
  rw [h_eq]
  have hnum : Measurable fun ω ↦
      ∑ i : Fin m, if i ∈ sel ω ∧ pA ω i (Y (testIdx i)) ≤ thr ω then (1 : ℝ) else 0 := by
    refine Finset.measurable_fun_sum Finset.univ fun i _ ↦ ?_
    have hmem : MeasurableSet {ω | i ∈ sel ω} :=
      (Set.toFinite {T : Finset (Fin m) | i ∈ T}).measurableSet.preimage hsel_meas
    have hle : MeasurableSet {ω | pA ω i (Y (testIdx i)) ≤ thr ω} :=
      measurableSet_le (measurable_adaptCalibP S hS_meas X hX_meas Y w i (Y (testIdx i))) hthr_meas
    exact Measurable.ite (hmem.inter hle) measurable_const measurable_const
  have hden : Measurable fun ω ↦ ((max 1 #(sel ω) : ℕ) : ℝ) :=
    (Measurable.of_discrete (f := fun T : Finset (Fin m) ↦ ((max 1 #T : ℕ) : ℝ))).comp hsel_meas
  exact hnum.div hden

/-- Integrability of the selective FCP of `adaptInfoSPProc` under any finite measure. -/
theorem integrable_selectiveFCP_adaptInfoSPProc {n m : ℕ} {Ω 𝒳 𝒴 : Type*} [Finite 𝒴]
    [MeasurableSpace Ω] [MeasurableSpace 𝒳] {μ : Measure Ω} [IsFiniteMeasure μ]
    (S : (Fin (n + m) → 𝒳) → 𝒴 → 𝒳 → ℝ)
    (hS_meas : ∀ y : 𝒴, Measurable fun p : (Fin (n + m) → 𝒳) × 𝒳 ↦ S p.1 y p.2)
    (X : Ω → Fin (n + m) → 𝒳) (hX_meas : Measurable X) (Y : Fin (n + m) → 𝒴)
    (ℐ : Set (Set 𝒴)) (hdown : IsDownwardClosed ℐ) (w : 𝒴 → ℝ) (α : ℝ) :
    Integrable (fun ω ↦ selectiveFCP (adaptInfoSPProc ℐ S (X ω) Y w α) (fun i ↦ Y (testIdx i)))
      μ := by
  refine Integrable.of_bound
    (measurable_selectiveFCP_adaptInfoSPProc S hS_meas X hX_meas Y ℐ hdown w α).aestronglyMeasurable
    1 (ae_of_all μ fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (selectiveFCP_nonneg _ _)]
  exact selectiveFCP_le_one _ _

private theorem adaptInfoSP_perIndex_integral_le {n m : ℕ} (hm : 0 < m)
    {Ω 𝒳 𝒴 : Type*} [Finite 𝒴] [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {S : (Fin (n + m) → 𝒳) → 𝒴 → 𝒳 → ℝ} (hS_inv : IsPermInvariantScore S)
    (hS_meas : ∀ y : 𝒴, Measurable fun p : (Fin (n + m) → 𝒳) × 𝒳 ↦ S p.1 y p.2)
    {X : Ω → Fin (n + m) → 𝒳} (hX_meas : Measurable X)
    (Y : Fin (n + m) → 𝒴) (h_exch : IsClassExchangeable Y X μ)
    (hinj : ∀ᵐ ω ∂μ, Function.Injective fun k : Fin (n + m) ↦ S (X ω) (Y k) (X ω k))
    (ℐ : Set (Set 𝒴)) (hdown : IsDownwardClosed ℐ)
    {w : 𝒴 → ℝ} (hw : ∀ y, 0 ≤ w y) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (i : Fin m) :
    let pA : Ω → Fin m → 𝒴 → ℝ := fun ω ↦ adaptCalibP S (X ω) Y w
    let K : Ω → ℕ := fun ω ↦
      stepUpLeaveOneOutCount (bhThreshold (Fin m) α) (fun j ↦ adjustedPValue ℐ (pA ω j)) i
    let f : Ω → ℝ := fun ω ↦
      if pA ω i (Y (testIdx i)) ≤ α * (K ω : ℝ) / (m : ℝ) then (K ω : ℝ)⁻¹ else 0
    Integrable f μ ∧
      ∫ ω, f ω ∂μ ≤
        α * w (Y (testIdx i)) /
          ((m : ℝ) * calibClassPropEst (fun j : Fin n ↦ Y (calIdx j)) (Y (testIdx i))) := by
  classical
  intro pA K f
  let piHat : 𝒴 → ℝ := calibClassPropEst fun j : Fin n ↦ Y (calIdx j)
  let y₀ : 𝒴 := Y (testIdx i)
  have hpi_pos : 0 < piHat y₀ := calibClassPropEst_pos _ _
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  rcases eq_or_lt_of_le (hw y₀) with hw0 | hw_pos
  · have hzero : ∀ ω, f ω = 0 := fun ω ↦ by
      have hp1 : pA ω i y₀ = 1 :=
        weightedClassCalibPValue_of_nonpos _ _ _ (by linarith)
      have hK_le : (K ω : ℝ) ≤ m := by
        exact_mod_cast (stepUpLeaveOneOutCount_le_card (bhThreshold (Fin m) α)
          (fun j ↦ adjustedPValue ℐ (pA ω j)) i).trans_eq (Fintype.card_fin m)
      have hthr_lt1 : α * (K ω : ℝ) / (m : ℝ) < 1 := by
        rw [div_lt_one hm_pos]
        calc α * (K ω : ℝ) ≤ α * (m : ℝ) := mul_le_mul_of_nonneg_left hK_le hα0
          _ < 1 * (m : ℝ) := mul_lt_mul_of_pos_right hα1 hm_pos
          _ = m := one_mul _
      have hnot : ¬ pA ω i y₀ ≤ α * (K ω : ℝ) / (m : ℝ) := by
        rw [hp1]
        exact not_le.mpr hthr_lt1
      simp only [f, y₀] at hnot ⊢
      simp [hnot]
    have hf_eq : f = fun _ ↦ (0 : ℝ) := funext hzero
    refine ⟨hf_eq ▸ integrable_zero Ω ℝ μ, ?_⟩
    rw [hf_eq, integral_zero]
    have hw0' : w y₀ = 0 := hw0.symm
    simp [hw0', y₀]
  · let c : ℝ := α * w y₀ / ((m : ℝ) * piHat y₀)
    have hc_nonneg : 0 ≤ c := by positivity
    let N : ℕ := classCalibCard Y i
    let U : Ω → ℝ := fun ω ↦ classCalibP S (X ω) Y i (Y (Fin.natAdd n i))
    let W : Ω → ClassCalibCondSpace Y i := fun ω ↦ classCalibW S (X ω) Y i
    let gridVal : Fin (N + 1) → ℝ := fun k ↦ ((k.1 + 1 : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ)
    let qPsi : Fin (N + 1) → ClassCalibCondSpace Y i → Fin m → ℝ := fun k w_cond j ↦
      if j = i then 0
      else adjustedPValue ℐ
        (weightedClassCalibPValue piHat w (classCalibPsi Y i (gridVal k) w_cond j))
    let g : ℝ → ClassCalibCondSpace Y i → ℝ := fun u w_cond ↦
      (stepUpLeaveOneOutCount (bhThreshold (Fin m) α) (qPsi (descRankIdx N u) w_cond) i : ℝ)
    have hU_meas : Measurable U :=
      measurable_classCalibP S X Y hS_meas hX_meas i (Y (Fin.natAdd n i))
    have hW_meas : Measurable W := measurable_classCalibW S X Y hS_meas hX_meas i
    have hU_le : ∀ᵐ ω ∂μ, U ω ≤ 1 := ae_of_all μ fun ω ↦ classCalibratedPValue_le_one _ _ _ _ _
    have hU_cond : IsCondSuperUniform U W μ :=
      IsCondSuperUniform.of_indepFun hU_meas hW_meas
        (indepFun_classCalibP_classCalibW S X Y hS_meas hX_meas hS_inv h_exch hinj i)
        (fun _ ht ↦ classCalibP_superUniform S X Y hS_meas hX_meas hS_inv h_exch hinj i ht)
    have hqPsi_meas : ∀ (k : Fin (N + 1)) (j : Fin m),
        Measurable fun w_cond : ClassCalibCondSpace Y i ↦ qPsi k w_cond j := by
      intro k j
      by_cases hj : j = i
      · simp only [qPsi, hj, ↓reduceIte]
        exact measurable_const
      · simp only [qPsi, hj, ↓reduceIte]
        refine measurable_adjustedPValue_of_finite ℐ hdown fun y ↦ ?_
        simp_rw [weightedClassCalibPValue_def]
        by_cases hwy : 0 < w y
        · simp only [hwy, ↓reduceIte]
          exact measurable_const.mul (measurable_classCalibPsi_at Y i (gridVal k) hj y)
        · simp only [hwy, ↓reduceIte]
          exact measurable_const
    have hg_meas : Measurable fun x : ℝ × ClassCalibCondSpace Y i ↦ g x.1 x.2 := by
      refine measurable_comp_descRankIdx N (f := fun k w_cond ↦
        (stepUpLeaveOneOutCount (bhThreshold (Fin m) α) (qPsi k w_cond) i : ℝ)) fun k ↦ ?_
      exact (Measurable.of_discrete (f := fun r : ℕ ↦ (r : ℝ))).comp
        (measurable_stepUpLeaveOneOutCount (bhThreshold (Fin m) α) (hqPsi_meas k) i)
    have hgrid_Icc : ∀ k : Fin (N + 1), gridVal k ∈ Set.Icc (0 : ℝ) 1 := fun k ↦ by
      refine ⟨by unfold gridVal; positivity, ?_⟩
      simp only [gridVal]
      rw [div_le_one (by positivity)]
      exact_mod_cast Nat.succ_le_of_lt k.2
    have hg_anti : ∀ w_cond, AntitoneOn (fun u ↦ g u w_cond) (Set.Icc (0 : ℝ) 1) := by
      intro w_cond u₁ _ u₂ _ hu
      have hk_le : descRankIdx N u₁ ≤ descRankIdx N u₂ := descRankIdx_monotone N hu
      have hgv_le : gridVal (descRankIdx N u₁) ≤ gridVal (descRankIdx N u₂) := by
        simp only [gridVal]
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        exact_mod_cast Nat.add_le_add_right hk_le 1
      have hq_le : ∀ j ≠ i,
          qPsi (descRankIdx N u₁) w_cond j ≤ qPsi (descRankIdx N u₂) w_cond j := by
        intro j hj
        simp only [qPsi, hj, ↓reduceIte]
        refine adjustedPValue_mono_of_downward hdown fun y ↦ ?_
        exact weightedClassCalibPValue_mono (calibClassPropEst_pos _ _).le
          (classCalibPsi_mono Y i w_cond j y (hgrid_Icc _) (hgrid_Icc _) hgv_le)
      exact Nat.cast_le.mpr (stepUpLeaveOneOutCount_anti_pvalues (bhThreshold (Fin m) α) i hq_le)
    have hg_pos : ∀ w_cond, ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 < g u w_cond := fun w_cond u _ ↦
      Nat.cast_pos.mpr (one_le_stepUpLeaveOneOutCount _ _ i)
    have hrep : ∀ᵐ ω ∂μ, ∀ (j : Fin m), j ≠ i → ∀ y : 𝒴,
        classCalibP S (X ω) Y j y = classCalibPsi Y i (U ω) (W ω) j y :=
      classCalibP_ae_eq_classCalibPsi S X Y i
        (hinj.mono fun _ hω ↦ classCalibScores_injective_of_all_inj S _ Y hω i)
    have hgrid_U : ∀ ω, gridVal (descRankIdx N (U ω)) = U ω := fun ω ↦ by
      have hrank : U ω =
          (descRank (classCalibScores S (X ω) Y i) (Fin.last N) : ℝ) / ((N + 1 : ℕ) : ℝ) :=
        classCalibP_true_eq_descRank_div S (X ω) Y i
      have hmem := descRank_mem_Icc (classCalibScores S (X ω) Y i) (Fin.last N)
      have hidx := descRankIdx_div N hmem.1 hmem.2
      rw [hrank, hidx]
      simp only [gridVal]
      have hsub : descRank (classCalibScores S (X ω) Y i) (Fin.last N) - 1 + 1 =
          descRank (classCalibScores S (X ω) Y i) (Fin.last N) := by
        have := hmem.1
        omega
      rw [hsub]
    have hf_ae : (fun ω ↦ if U ω ≤ c * g (U ω) (W ω) then (g (U ω) (W ω))⁻¹ else 0) =ᵐ[μ] f := by
      filter_upwards [hrep] with ω hω
      have hg_eq : g (U ω) (W ω) = (K ω : ℝ) := by
        simp only [g, K]
        congr 1
        refine stepUpLeaveOneOutCount_congr (bhThreshold (Fin m) α) fun j hj ↦ ?_
        simp only [qPsi, hj, ↓reduceIte, hgrid_U ω]
        congr 1
        funext y
        change weightedClassCalibPValue piHat w (classCalibPsi Y i (U ω) (W ω) j) y =
          weightedClassCalibPValue piHat w (classCalibP S (X ω) Y j) y
        congr 1
        funext y'
        exact (hω j hj y').symm
      have hcond_iff :
          U ω ≤ c * (K ω : ℝ) ↔ pA ω i y₀ ≤ α * (K ω : ℝ) / (m : ℝ) := by
        have hp_eq : pA ω i y₀ = (piHat y₀ / w y₀) * U ω :=
          weightedClassCalibPValue_of_pos piHat w (classCalibP S (X ω) Y i) hw_pos
        rw [hp_eq]
        have hfac_pos : 0 < piHat y₀ / w y₀ := div_pos hpi_pos hw_pos
        constructor
        · intro hle
          calc (piHat y₀ / w y₀) * U ω
              ≤ (piHat y₀ / w y₀) * (c * (K ω : ℝ)) :=
                mul_le_mul_of_nonneg_left hle hfac_pos.le
            _ = α * (K ω : ℝ) / (m : ℝ) := by
                simp only [c]
                field_simp [hm_pos.ne', hpi_pos.ne', hw_pos.ne']
        · intro hle
          have hmul := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hfac_pos.le)
          rw [inv_mul_cancel_left₀ hfac_pos.ne'] at hmul
          refine hmul.trans_eq ?_
          simp only [c]
          field_simp [hm_pos.ne', hpi_pos.ne', hw_pos.ne']
      simp only [hg_eq, f]
      change (if U ω ≤ c * (K ω : ℝ) then (K ω : ℝ)⁻¹ else 0) =
        if pA ω i y₀ ≤ α * (K ω : ℝ) / (m : ℝ) then (K ω : ℝ)⁻¹ else 0
      by_cases h : U ω ≤ c * (K ω : ℝ)
      · simp [h, hcond_iff.mp h]
      · simp [h, mt hcond_iff.mpr h]
    have hint_g := integrable_inv_of_isCondSuperUniform_antitoneOn hU_meas hW_meas hU_le hU_cond
      hg_meas hg_anti hg_pos hc_nonneg
    have hle_g := integral_inv_le_of_isCondSuperUniform_antitoneOn hU_meas hW_meas hU_le hU_cond
      hg_meas hg_anti hg_pos hc_nonneg
    exact ⟨hint_g.congr hf_ae, (integral_congr_ae hf_ae.symm).trans_le hle_g⟩

/-- Weighted class-conditional FCR bound for `Adapt-InfoSP`: in the class-conditional model with
deterministic labels `Y`, class-exchangeable covariates `X`, permutation-invariant score `S` with
a.s. no ties, downward-closed informative family `ℐ`, nonnegative weights `w`, and target level
`α ∈ [0, 1)`, `Adapt-InfoSP` satisfies the class-conditional FCR upper bound (`equ-boundadapt`). -/
theorem adaptInfoSP_classCond_fcr_le {n m : ℕ} (hm : 0 < m)
    {Ω 𝒳 𝒴 : Type*} [Fintype 𝒴] [DecidableEq 𝒴] [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {S : (Fin (n + m) → 𝒳) → 𝒴 → 𝒳 → ℝ} (hS_inv : IsPermInvariantScore S)
    (hS_meas : ∀ y : 𝒴, Measurable fun p : (Fin (n + m) → 𝒳) × 𝒳 ↦ S p.1 y p.2)
    {X : Ω → Fin (n + m) → 𝒳} (hX_meas : Measurable X)
    (Y : Fin (n + m) → 𝒴) (h_exch : IsClassExchangeable Y X μ)
    (hinj : ∀ᵐ ω ∂μ, Function.Injective fun k : Fin (n + m) ↦ S (X ω) (Y k) (X ω k))
    (ℐ : Set (Set 𝒴)) (hdown : IsDownwardClosed ℐ)
    {w : 𝒴 → ℝ} (hw : ∀ y, 0 ≤ w y) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    selectiveFCR μ (fun ω ↦ adaptInfoSPProc ℐ S (X ω) Y w α) (fun _ i ↦ Y (testIdx i)) ≤
      α * ∑ y : 𝒴, w y * (((n + 1 : ℕ) : ℝ) / (m : ℝ)) *
        ((#(Finset.univ.filter fun i : Fin m ↦ Y (testIdx i) = y) : ℕ) : ℝ) /
        ((#(Finset.univ.filter fun j : Fin n ↦ Y (calIdx j) = y) + 1 : ℕ) : ℝ) := by
  classical
  let pA : Ω → Fin m → 𝒴 → ℝ := fun ω ↦ adaptCalibP S (X ω) Y w
  let qA : Ω → Fin m → ℝ := fun ω i ↦ adjustedPValue ℐ (pA ω i)
  let K : Fin m → Ω → ℕ := fun i ω ↦ stepUpLeaveOneOutCount (bhThreshold (Fin m) α) (qA ω) i
  let term : Fin m → Ω → ℝ := fun i ω ↦
    if pA ω i (Y (testIdx i)) ≤ α * (K i ω : ℝ) / (m : ℝ) then (K i ω : ℝ)⁻¹ else 0
  have hper : ∀ i : Fin m, Integrable (term i) μ ∧
      ∫ ω, term i ω ∂μ ≤
        α * w (Y (testIdx i)) /
          ((m : ℝ) * calibClassPropEst (fun j : Fin n ↦ Y (calIdx j)) (Y (testIdx i))) :=
    fun i ↦ adaptInfoSP_perIndex_integral_le hm hS_inv hS_meas hX_meas Y h_exch hinj ℐ hdown hw
      hα0 hα1 i
  have hfcp_int : Integrable
      (fun ω ↦ selectiveFCP (adaptInfoSPProc ℐ S (X ω) Y w α) (fun i ↦ Y (testIdx i))) μ :=
    integrable_selectiveFCP_adaptInfoSPProc S hS_meas X hX_meas Y ℐ hdown w α
  have hτ : MonotoneOn (bhThreshold (Fin m) α) (Set.Icc 1 (Fintype.card (Fin m))) :=
    (monotone_bhThreshold (Fin m) hα0).monotoneOn _
  have hpointwise : ∀ ω,
      selectiveFCP (adaptInfoSPProc ℐ S (X ω) Y w α) (fun i ↦ Y (testIdx i)) ≤
        ∑ i : Fin m, term i ω := by
    intro ω
    let R : Finset (Fin m) := infoSPSelection ℐ (pA ω) α
    rw [selectiveFCP_def, adaptInfoSPProc_def, infoSPProc_sel]
    have hnum_eq :
        ((#(@Finset.filter (Fin m)
          (fun i ↦ Y (testIdx i) ∉ (infoSPProc ℐ (pA ω) α).pred i)
          (Classical.decPred _) R) : ℕ) : ℝ) / ((max 1 #R : ℕ) : ℝ) =
        ∑ i ∈ R,
          if pA ω i (Y (testIdx i)) ≤ α * (#R : ℝ) / (m : ℝ)
            then ((max 1 #R : ℕ) : ℝ)⁻¹ else 0 := by
      rw [Finset.card_filter, Nat.cast_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [infoSPProc_pred, infoSPThreshold_def, Fintype.card_fin, mem_conformalPredSet_iff,
        not_lt]
      split_ifs <;> simp [div_eq_mul_inv, R]
    change ((#(@Finset.filter (Fin m)
      (fun i ↦ Y (testIdx i) ∉ (infoSPProc ℐ (pA ω) α).pred i)
      (Classical.decPred _) R) : ℕ) : ℝ) / ((max 1 #R : ℕ) : ℝ) ≤ _
    rw [hnum_eq]
    have hsum_eq : ∑ i ∈ R,
        (if pA ω i (Y (testIdx i)) ≤ α * (#R : ℝ) / (m : ℝ)
          then ((max 1 #R : ℕ) : ℝ)⁻¹ else 0) =
        ∑ i ∈ R, term i ω := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi_su : i ∈ stepUpSet (bhThreshold (Fin m) α) (qA ω) := hi
      have hcard_pos : 1 ≤ #R := Finset.card_pos.mpr ⟨i, hi⟩
      have hcard_le : #R ≤ Fintype.card (Fin m) := Finset.card_le_univ R
      have hK_eq : K i ω = #R :=
        ((mem_stepUpSet_and_card_eq_iff hτ (qA ω) hcard_pos hcard_le).mp ⟨hi_su, rfl⟩).2
      have hmax : max 1 #R = #R := max_eq_right hcard_pos
      simp only [term, hK_eq, hmax]
    rw [hsum_eq]
    exact Finset.sum_le_univ_sum_of_nonneg fun i ↦ by
      simp only [term]
      split_ifs <;> positivity
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hsum_eval :
      ∑ i : Fin m,
        α * w (Y (testIdx i)) /
          ((m : ℝ) * calibClassPropEst (fun j : Fin n ↦ Y (calIdx j)) (Y (testIdx i))) =
      α * ∑ y : 𝒴, w y * (((n + 1 : ℕ) : ℝ) / (m : ℝ)) *
        ((#(Finset.univ.filter fun i : Fin m ↦ Y (testIdx i) = y) : ℕ) : ℝ) /
        ((#(Finset.univ.filter fun j : Fin n ↦ Y (calIdx j) = y) + 1 : ℕ) : ℝ) := by
    rw [← Finset.sum_fiberwise Finset.univ (fun i : Fin m ↦ Y (testIdx i)), Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    have hconst : ∀ i ∈ Finset.univ.filter (fun i : Fin m ↦ Y (testIdx i) = y),
        α * w (Y (testIdx i)) /
          ((m : ℝ) * calibClassPropEst (fun j : Fin n ↦ Y (calIdx j)) (Y (testIdx i))) =
        α * w y / ((m : ℝ) * calibClassPropEst (fun j : Fin n ↦ Y (calIdx j)) y) := by
      intro i hi
      rw [(Finset.mem_filter.mp hi).2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, calibClassPropEst_eq]
    have hden_pos :
        (0 : ℝ) < ((#(Finset.univ.filter fun j : Fin n ↦ Y (calIdx j) = y) + 1 : ℕ) : ℝ) := by
      positivity
    have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hcomm : ((1 + #(Finset.univ.filter fun j : Fin n ↦ Y (calIdx j) = y) : ℕ) : ℝ) =
        ((#(Finset.univ.filter fun j : Fin n ↦ Y (calIdx j) = y) + 1 : ℕ) : ℝ) := by
      norm_cast
      omega
    rw [hcomm]
    field_simp [hm_pos.ne', hn1_pos.ne', hden_pos.ne']
  rw [selectiveFCR_def]
  calc ∫ ω, selectiveFCP (adaptInfoSPProc ℐ S (X ω) Y w α) (fun i ↦ Y (testIdx i)) ∂μ
      ≤ ∫ ω, ∑ i : Fin m, term i ω ∂μ :=
        integral_mono hfcp_int (integrable_finsetSum Finset.univ fun i _ ↦ (hper i).1) hpointwise
    _ = ∑ i : Fin m, ∫ ω, term i ω ∂μ :=
        integral_finsetSum Finset.univ fun i _ ↦ (hper i).1
    _ ≤ ∑ i : Fin m,
          α * w (Y (testIdx i)) /
            ((m : ℝ) * calibClassPropEst (fun j : Fin n ↦ Y (calIdx j)) (Y (testIdx i))) :=
        Finset.sum_le_sum fun i _ ↦ (hper i).2
    _ = α * ∑ y : 𝒴, w y * (((n + 1 : ℕ) : ℝ) / (m : ℝ)) *
          ((#(Finset.univ.filter fun i : Fin m ↦ Y (testIdx i) = y) : ℕ) : ℝ) /
          ((#(Finset.univ.filter fun j : Fin n ↦ Y (calIdx j) = y) + 1 : ℕ) : ℝ) :=
        hsum_eval

private theorem measurable_selectiveFCP_postProcess_adaptInfoSPProc {n m : ℕ} {Ω 𝒳 𝒴 : Type*}
    [Finite 𝒴] [MeasurableSpace Ω] [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    [DiscreteMeasurableSpace 𝒴]
    (S : (Fin (n + m) → 𝒳) → 𝒴 → 𝒳 → ℝ)
    (hS_meas : ∀ y : 𝒴, Measurable fun p : (Fin (n + m) → 𝒳) × 𝒳 ↦ S p.1 y p.2)
    (X : Ω → Fin (n + m) → 𝒳) (hX_meas : Measurable X) (Y : Fin (n + m) → 𝒴)
    (ℐ : Set (Set 𝒴)) (hdown : IsDownwardClosed ℐ) (w : 𝒴 → ℝ) (α : ℝ)
    (y₀ : Ω → Fin m → 𝒴) (hy₀_meas : ∀ i, Measurable fun ω ↦ y₀ ω i) :
    Measurable fun ω ↦
      selectiveFCP (postProcessClassif (y₀ ω) (adaptInfoSPProc ℐ S (X ω) Y w α))
        (fun i ↦ Y (testIdx i)) := by
  classical
  let pA : Ω → Fin m → 𝒴 → ℝ := fun ω ↦ adaptCalibP S (X ω) Y w
  let sel : Ω → Finset (Fin m) := fun ω ↦ infoSPSelection ℐ (pA ω) α
  let thr : Ω → ℝ := fun ω ↦ infoSPThreshold ℐ (pA ω) α
  have hsel_meas : Measurable sel := measurable_bhRejectionSet α fun i ↦
    measurable_adjustedPValue_of_finite ℐ hdown fun y ↦
      measurable_adaptCalibP S hS_meas X hX_meas Y w i y
  have hthr_meas : Measurable thr :=
    (measurable_const.mul ((Measurable.of_discrete (f := fun T : Finset (Fin m) ↦ (#T : ℝ))).comp
      hsel_meas)).div_const _
  let bad : Fin m → Ω → Prop := fun i ω ↦
    i ∈ sel ω ∧ ((∀ y : 𝒴, pA ω i y ≤ thr ω) ∧ Y (testIdx i) ≠ y₀ ω i ∨
      (∃ y : 𝒴, thr ω < pA ω i y) ∧ pA ω i (Y (testIdx i)) ≤ thr ω)
  have h_eq :
      (fun ω ↦ selectiveFCP (postProcessClassif (y₀ ω) (adaptInfoSPProc ℐ S (X ω) Y w α))
        (fun i ↦ Y (testIdx i))) =
      fun ω ↦ (∑ i : Fin m, if bad i ω then (1 : ℝ) else 0) / ((max 1 #(sel ω) : ℕ) : ℝ) := by
    ext ω; rw [selectiveFCP_def]; congr 1
    have hcard : #(@Finset.filter (Fin m)
        (fun i ↦ Y (testIdx i) ∉
          (postProcessClassif (y₀ ω) (adaptInfoSPProc ℐ S (X ω) Y w α)).pred i)
        (Classical.decPred _) (sel ω)) = ∑ i : Fin m, if bad i ω then (1 : ℕ) else 0 := by
      rw [Finset.card_filter]; symm
      rw [← Finset.sum_subset (Finset.subset_univ (sel ω))]
      · refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hpred : (postProcessClassif (y₀ ω) (adaptInfoSPProc ℐ S (X ω) Y w α)).pred i =
            @ite (Set 𝒴) (conformalPredSet (pA ω i) (thr ω) = ∅) (Classical.propDecidable _)
              {y₀ ω i} (conformalPredSet (pA ω i) (thr ω)) := rfl
        have hem_iff : conformalPredSet (pA ω i) (thr ω) = ∅ ↔ ∀ y : 𝒴, pA ω i y ≤ thr ω := by
          simp only [Set.eq_empty_iff_forall_notMem, mem_conformalPredSet_iff, not_lt]
        have hiff : bad i ω ↔ Y (testIdx i) ∉
            (postProcessClassif (y₀ ω) (adaptInfoSPProc ℐ S (X ω) Y w α)).pred i := by
          rw [hpred]
          by_cases hem : conformalPredSet (pA ω i) (thr ω) = ∅
          · have hall := hem_iff.mp hem
            have hnotex : ¬ ∃ y : 𝒴, thr ω < pA ω i y := fun ⟨y, hy⟩ ↦ (not_lt.mpr (hall y)) hy
            simp [bad, hi, hem, hall, hnotex]
          · have hex : ∃ y : 𝒴, thr ω < pA ω i y := by
              rw [hem_iff] at hem; push Not at hem; exact hem
            have hnotall : ¬ ∀ y : 𝒴, pA ω i y ≤ thr ω := fun h ↦ hem (hem_iff.mpr h)
            simp [bad, hi, hem, hex, hnotall, mem_conformalPredSet_iff, not_lt]
        by_cases h1 : bad i ω
        · rw [ite_eq_left h1, ite_eq_left (hiff.mp h1)]
        · rw [ite_eq_right h1, ite_eq_right (mt hiff.mpr h1)]
      · intro i _ hi; simp [bad, hi]
    change ((#(@Finset.filter (Fin m) (fun i ↦ Y (testIdx i) ∉
      (postProcessClassif (y₀ ω) (adaptInfoSPProc ℐ S (X ω) Y w α)).pred i)
      (Classical.decPred _) (sel ω)) : ℕ) : ℝ) = _
    rw [hcard]; push_cast
    exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> simp
  rw [h_eq]
  have hnum : Measurable fun ω ↦ ∑ i : Fin m, if bad i ω then (1 : ℝ) else 0 := by
    refine Finset.measurable_fun_sum Finset.univ fun i _ ↦ ?_
    have hmem : MeasurableSet {ω | i ∈ sel ω} :=
      (Set.toFinite {T : Finset (Fin m) | i ∈ T}).measurableSet.preimage hsel_meas
    have hall : MeasurableSet {ω | ∀ y : 𝒴, pA ω i y ≤ thr ω} := by
      rw [show {ω | ∀ y : 𝒴, pA ω i y ≤ thr ω} = ⋂ y : 𝒴, {ω | pA ω i y ≤ thr ω} by
        ext ω; simp]
      exact MeasurableSet.iInter fun y ↦
        measurableSet_le (measurable_adaptCalibP S hS_meas X hX_meas Y w i y) hthr_meas
    have hne : MeasurableSet {ω | Y (testIdx i) ≠ y₀ ω i} :=
      (measurableSet_eq_fun measurable_const (hy₀_meas i)).compl
    have hex : MeasurableSet {ω | ∃ y : 𝒴, thr ω < pA ω i y} := by
      rw [show {ω | ∃ y : 𝒴, thr ω < pA ω i y} = ⋃ y : 𝒴, {ω | thr ω < pA ω i y} by
        ext ω; simp]
      exact MeasurableSet.iUnion fun y ↦
        measurableSet_lt hthr_meas (measurable_adaptCalibP S hS_meas X hX_meas Y w i y)
    have hle : MeasurableSet {ω | pA ω i (Y (testIdx i)) ≤ thr ω} :=
      measurableSet_le (measurable_adaptCalibP S hS_meas X hX_meas Y w i (Y (testIdx i))) hthr_meas
    exact Measurable.ite (hmem.inter ((hall.inter hne).union (hex.inter hle)))
      measurable_const measurable_const
  exact hnum.div ((Measurable.of_discrete (f := fun T : Finset (Fin m) ↦
    ((max 1 #T : ℕ) : ℝ))).comp hsel_meas)

/-- Post-processed classification variant of `adaptInfoSP_classCond_fcr_le`: replacing empty
prediction sets via `postProcessClassif` preserves the class-conditional FCR bound
(`equ-boundadapt`). -/
theorem adaptInfoSP_postProcessClassif_classCond_fcr_le {n m : ℕ} (hm : 0 < m)
    {Ω 𝒳 𝒴 : Type*} [Fintype 𝒴] [DecidableEq 𝒴] [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    [MeasurableSpace 𝒴] [DiscreteMeasurableSpace 𝒴]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {S : (Fin (n + m) → 𝒳) → 𝒴 → 𝒳 → ℝ} (hS_inv : IsPermInvariantScore S)
    (hS_meas : ∀ y : 𝒴, Measurable fun p : (Fin (n + m) → 𝒳) × 𝒳 ↦ S p.1 y p.2)
    {X : Ω → Fin (n + m) → 𝒳} (hX_meas : Measurable X)
    (Y : Fin (n + m) → 𝒴) (h_exch : IsClassExchangeable Y X μ)
    (hinj : ∀ᵐ ω ∂μ, Function.Injective fun k : Fin (n + m) ↦ S (X ω) (Y k) (X ω k))
    (ℐ : Set (Set 𝒴)) (hdown : IsDownwardClosed ℐ)
    {w : 𝒴 → ℝ} (hw : ∀ y, 0 ≤ w y) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (y₀ : Ω → Fin m → 𝒴) (hy₀_meas : ∀ i, Measurable fun ω ↦ y₀ ω i) :
    selectiveFCR μ
      (fun ω ↦ postProcessClassif (y₀ ω) (adaptInfoSPProc ℐ S (X ω) Y w α))
      (fun _ i ↦ Y (testIdx i)) ≤
      α * ∑ y : 𝒴, w y * (((n + 1 : ℕ) : ℝ) / (m : ℝ)) *
        ((#(Finset.univ.filter fun i : Fin m ↦ Y (testIdx i) = y) : ℕ) : ℝ) /
        ((#(Finset.univ.filter fun j : Fin n ↦ Y (calIdx j) = y) + 1 : ℕ) : ℝ) := by
  have hint_post : Integrable
      (fun ω ↦ selectiveFCP (postProcessClassif (y₀ ω) (adaptInfoSPProc ℐ S (X ω) Y w α))
        (fun i ↦ Y (testIdx i))) μ :=
    Integrable.of_bound
      (measurable_selectiveFCP_postProcess_adaptInfoSPProc S hS_meas X hX_meas Y ℐ hdown w α
        y₀ hy₀_meas).aestronglyMeasurable 1 (ae_of_all μ fun ω ↦ by
      rw [Real.norm_of_nonneg (selectiveFCP_nonneg _ _)]; exact selectiveFCP_le_one _ _)
  have hint_raw :=
    integrable_selectiveFCP_adaptInfoSPProc (μ := μ) S hS_meas X hX_meas Y ℐ hdown w α
  have hmono := integral_mono hint_post hint_raw fun ω ↦
    selectiveFCP_postProcessClassif_le (y₀ ω) _ _
  exact hmono.trans
    (adaptInfoSP_classCond_fcr_le hm hS_inv hS_meas hX_meas Y h_exch hinj ℐ hdown hw hα0 hα1)

end ClassConditionalFCR

/-! ### 3. i.i.d. FCR control for Adapt-InfoSP -/

section IIDFCR

private theorem measurableSet_eq_labelVec {κ Ω 𝒴 : Type*} [Finite κ]
    [MeasurableSpace Ω] [MeasurableSpace 𝒴] [DiscreteMeasurableSpace 𝒴]
    {Y : Ω → κ → 𝒴} (hY_meas : Measurable Y) (y : κ → 𝒴) :
    MeasurableSet {ω | Y ω = y} := by
  rw [show {ω | Y ω = y} = ⋂ k : κ, (fun ω ↦ Y ω k) ⁻¹' {y k} by ext ω; simp [funext_iff]]
  exact MeasurableSet.iInter fun k ↦
    MeasurableSet.of_discrete.preimage ((measurable_pi_apply k).comp hY_meas)

private theorem integrable_of_discrete_labelVec {κ Ω 𝒴 : Type*} [Finite κ] [Finite 𝒴]
    [MeasurableSpace Ω] [MeasurableSpace 𝒴] [DiscreteMeasurableSpace 𝒴] {μ : Measure Ω}
    {Y : Ω → κ → 𝒴} (hY_meas : Measurable Y) (F : (κ → 𝒴) → Ω → ℝ)
    (hF : ∀ y : κ → 𝒴, Integrable (F y) μ) :
    Integrable (fun ω ↦ F (Y ω) ω) μ := by
  classical
  have : Fintype (κ → 𝒴) := Fintype.ofFinite _
  have h_decomp : (fun ω ↦ F (Y ω) ω) =
      fun ω ↦ ∑ y : κ → 𝒴, {ω' | Y ω' = y}.indicator (F y) ω := by
    ext ω
    rw [Finset.sum_eq_single (Y ω)]
    · simp
    · intro y _ hy; simp [Ne.symm hy]
    · intro hnot; exact absurd (Finset.mem_univ (Y ω)) hnot
  rw [h_decomp]
  exact integrable_finsetSum Finset.univ fun y _ ↦
    (hF y).indicator (measurableSet_eq_labelVec hY_meas y)

/-- Conditioning an exchangeable pair `(X, Y)` on a fixed discrete label vector `{ω | Y ω = y}`
yields class-preserving exchangeability `IsClassExchangeable y X (μ[|{ω | Y ω = y}])`. -/
theorem isClassExchangeable_cond_of_isExchangeable {κ Ω 𝒳 𝒴 : Type*} [Finite κ]
    [MeasurableSpace Ω] [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [DiscreteMeasurableSpace 𝒴]
    {μ : Measure Ω} {X : Ω → κ → 𝒳} {Y : Ω → κ → 𝒴}
    (hX_meas : Measurable X) (hY_meas : Measurable Y)
    (h_exch : IsExchangeable (fun ω k ↦ (X ω k, Y ω k)) μ) (y : κ → 𝒴) :
    IsClassExchangeable y X (μ[|{ω | Y ω = y}]) := by
  have hE := measurableSet_eq_labelVec hY_meas y
  intro σ hσ
  have hXσ_meas : Measurable fun ω k ↦ X ω (σ k) :=
    Measurable.of_eval fun k ↦ (measurable_pi_apply (σ k)).comp hX_meas
  ext A hA
  rw [Measure.map_apply hXσ_meas hA, Measure.map_apply hX_meas hA,
    ProbabilityTheory.cond_apply hE, ProbabilityTheory.cond_apply hE]
  congr 1
  let B : Set (κ → 𝒳 × 𝒴) := {p | (fun k ↦ (p k).2) = y ∧ (fun k ↦ (p k).1) ∈ A}
  have hB : MeasurableSet B :=
    (measurableSet_eq_labelVec (Measurable.of_eval fun k ↦
      measurable_snd.comp (measurable_pi_apply k)) y).inter
      (hA.preimage (Measurable.of_eval fun k ↦ measurable_fst.comp (measurable_pi_apply k)))
  have hξ_meas : Measurable fun ω k ↦ (X ω k, Y ω k) :=
    Measurable.of_eval fun k ↦
      ((measurable_pi_apply k).comp hX_meas).prodMk ((measurable_pi_apply k).comp hY_meas)
  have hξσ_meas : Measurable fun ω k ↦ (X ω (σ k), Y ω (σ k)) :=
    Measurable.of_eval fun k ↦
      ((measurable_pi_apply (σ k)).comp hX_meas).prodMk ((measurable_pi_apply (σ k)).comp hY_meas)
  have hpre1 : (fun ω k ↦ (X ω (σ k), Y ω (σ k))) ⁻¹' B =
      {ω | Y ω = y} ∩ (fun ω k ↦ X ω (σ k)) ⁻¹' A := by
    ext ω; simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_ofPred_eq, B]
    refine and_congr_left fun _ ↦ ⟨fun h ↦ funext fun k ↦ ?_, fun h ↦ funext fun k ↦ ?_⟩
    · simpa only [Equiv.apply_symm_apply] using (congrFun h (σ.symm k)).trans (hσ (σ.symm k)).symm
    · rw [h, hσ k]
  rw [← hpre1, ← show (fun ω k ↦ (X ω k, Y ω k)) ⁻¹' B = {ω | Y ω = y} ∩ X ⁻¹' A from rfl,
    ← Measure.map_apply hξσ_meas hB, h_exch σ, Measure.map_apply hξ_meas hB]

/-- Under i.i.d. labels `Y`, the calibration class count `#{j : Fin n | Y ω (calIdx j) = k}` has
law `ProbabilityTheory.binomial n pk`, where `pk` is the marginal probability of class `k`. -/
theorem hasLaw_card_filter_calIdx_binomial {n m : ℕ} {Ω 𝒴 : Type*} [DecidableEq 𝒴]
    [MeasurableSpace Ω] [MeasurableSpace 𝒴] [DiscreteMeasurableSpace 𝒴]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Y : Ω → Fin (n + m) → 𝒴} (hY_meas : Measurable Y)
    (hY_indep : iIndepFun (fun idx ω ↦ Y ω idx) μ)
    (k : 𝒴) (pk : unitInterval)
    (hprob : ∀ j : Fin n, μ.real {ω | Y ω (calIdx j) = k} = (pk : ℝ)) :
    HasLaw (fun ω ↦ #(Finset.univ.filter fun j : Fin n ↦ Y ω (calIdx j) = k))
      (ProbabilityTheory.binomial n pk) μ := by
  let T : Ω → ℕ := fun ω ↦ #(Finset.univ.filter fun j : Fin n ↦ Y ω (calIdx j) = k)
  have hT_meas : Measurable T := by
    rw [show T = fun ω ↦ ∑ j : Fin n, if Y ω (calIdx j) = k then (1 : ℕ) else 0 by
      ext ω; simp only [T, Finset.card_filter]]
    exact Finset.measurable_fun_sum _ fun j _ ↦ Measurable.ite
      ((MeasurableSet.of_discrete (s := ({k} : Set 𝒴))).preimage
        ((measurable_pi_apply (calIdx j)).comp hY_meas)) measurable_const measurable_const
  have hcal_indep : iIndepFun (fun (j : Fin n) ω ↦ Y ω (calIdx j)) μ :=
    hY_indep.precomp (Fin.castAdd_injective n m)
  refine ⟨hT_meas.aemeasurable, Measure.ext_of_singleton fun r ↦ ?_⟩
  rw [Measure.map_apply hT_meas (measurableSet_singleton r), ProbabilityTheory.binomial_singleton]
  have h_real_eq : μ.real (T ⁻¹' {r}) =
      (n.choose r : ℝ) * (pk : ℝ) ^ r * (1 - (pk : ℝ)) ^ (n - r) := by
    let P : Finset (Finset (Fin n)) := Finset.powersetCard r Finset.univ
    let E : Finset (Fin n) → Set Ω := fun A ↦
      {ω | (Finset.univ.filter fun j : Fin n ↦ Y ω (calIdx j) = k) = A}
    have hE_eq : ∀ A : Finset (Fin n),
        E A = ⋂ j : Fin n, (fun ω ↦ Y ω (calIdx j)) ⁻¹' (if j ∈ A then {k} else {k}ᶜ) := fun A ↦ by
      ext ω; simp only [E, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage, Finset.ext_iff,
        Finset.mem_filter, Finset.mem_univ, true_and]
      exact forall_congr' fun j ↦ by by_cases hj : j ∈ A <;> simp [hj]
    have hE_meas : ∀ A : Finset (Fin n), MeasurableSet (E A) := fun A ↦ by
      rw [hE_eq A]
      exact MeasurableSet.iInter fun j ↦
        MeasurableSet.of_discrete.preimage ((measurable_pi_apply (calIdx j)).comp hY_meas)
    have hT_decomp : T ⁻¹' {r} = ⋃ A ∈ P, E A := by
      ext ω; simp only [T, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, P,
        Finset.mem_powersetCard, Finset.subset_univ, true_and, E, Set.mem_ofPred_eq]
      exact ⟨fun h ↦ ⟨_, h, rfl⟩, fun ⟨_, hA, hEq⟩ ↦ hEq ▸ hA⟩
    have hdisj : Set.PairwiseDisjoint (P : Set (Finset (Fin n))) E := fun _ _ _ _ hne ↦
      Set.disjoint_left.mpr fun _ h₁ h₂ ↦ hne (h₁.symm.trans h₂)
    have hE_real : ∀ A ∈ P, μ.real (E A) = (pk : ℝ) ^ r * (1 - (pk : ℝ)) ^ (n - r) := by
      intro A hA
      have hcardA : #A = r := (Finset.mem_powersetCard.mp hA).2
      have hmeas_E : μ (E A) =
          ∏ j : Fin n, μ ((fun ω ↦ Y ω (calIdx j)) ⁻¹' (if j ∈ A then {k} else {k}ᶜ)) := by
        rw [hE_eq A]
        exact hcal_indep.meas_iInter fun j ↦
          ⟨if j ∈ A then {k} else {k}ᶜ, MeasurableSet.of_discrete, rfl⟩
      rw [Measure.real, hmeas_E, ENNReal.toReal_prod]
      have hfac : ∀ j : Fin n,
          (μ ((fun ω ↦ Y ω (calIdx j)) ⁻¹' (if j ∈ A then {k} else {k}ᶜ))).toReal =
            if j ∈ A then (pk : ℝ) else 1 - (pk : ℝ) := fun j ↦ by
        by_cases hj : j ∈ A
        · simp only [hj, ↓reduceIte]; exact hprob j
        · simp only [hj, ↓reduceIte]
          have hms : MeasurableSet {ω | Y ω (calIdx j) = k} :=
            (MeasurableSet.of_discrete (s := ({k} : Set 𝒴))).preimage
              ((measurable_pi_apply (calIdx j)).comp hY_meas)
          change μ.real ({ω | Y ω (calIdx j) = k}ᶜ) = 1 - (pk : ℝ)
          rw [measureReal_compl hms, probReal_univ, hprob j]
      simp_rw [hfac]; rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
      have h1 : (Finset.univ.filter fun j : Fin n ↦ j ∈ A) = A := by ext j; simp
      have h2 : #(Finset.univ.filter fun j : Fin n ↦ j ∉ A) = n - r := by
        have hpart : #(Finset.univ.filter fun j : Fin n ↦ j ∈ A) +
            #(Finset.univ.filter fun j : Fin n ↦ j ∉ A) = n := by
          rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
          rw [Finset.sum_congr rfl fun j _ ↦ show
            (if j ∈ A then (1 : ℕ) else 0) + (if j ∉ A then 1 else 0) = 1 from by
              by_cases hj : j ∈ A <;> simp [hj]]
          simp
        rw [h1, hcardA] at hpart; omega
      rw [h1, hcardA, h2]
    rw [hT_decomp, measureReal_biUnion_finset hdisj (fun A _ ↦ hE_meas A),
      Finset.sum_congr rfl hE_real, Finset.sum_const, nsmul_eq_mul,
      show #P = n.choose r by simp [P, Finset.card_powersetCard]]
    ring
  rw [← h_real_eq, ofReal_measureReal (measure_ne_top μ _)]

private theorem iid_ratio_integral_le {n m : ℕ} (hm : 0 < m)
    {Ω 𝒴 : Type*} [DecidableEq 𝒴] [MeasurableSpace Ω] [MeasurableSpace 𝒴]
    [DiscreteMeasurableSpace 𝒴] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Y : Ω → Fin (n + m) → 𝒴} (hY_meas : Measurable Y)
    (hY_indep : iIndepFun (fun idx ω ↦ Y ω idx) μ)
    (hY_ident : ∀ k l : Fin (n + m), IdentDistrib (fun ω ↦ Y ω k) (fun ω ↦ Y ω l) μ μ)
    (k : 𝒴) :
    (((n + 1 : ℕ) : ℝ) / (m : ℝ)) *
      ∫ ω, ((#(Finset.univ.filter fun i : Fin m ↦ Y ω (testIdx i) = k) : ℕ) : ℝ) /
        ((#(Finset.univ.filter fun j : Fin n ↦ Y ω (calIdx j) = k) + 1 : ℕ) : ℝ) ∂μ ≤ 1 := by
  let Ntest : Ω → ℕ := fun ω ↦ #(Finset.univ.filter fun i : Fin m ↦ Y ω (testIdx i) = k)
  let Ncal : Ω → ℕ := fun ω ↦ #(Finset.univ.filter fun j : Fin n ↦ Y ω (calIdx j) = k)
  let S_cal : Finset (Fin (n + m)) := Finset.univ.image calIdx
  let S_test : Finset (Fin (n + m)) := Finset.univ.image testIdx
  have hdisj : Disjoint S_cal S_test := Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h2
    have hval := congrArg Fin.val hi; change n + i.1 = j.1 at hval; have hj := j.2; omega
  have hindep_sets := hY_indep.indepFun_finset S_test S_cal hdisj.symm
    (fun idx ↦ (measurable_pi_apply idx).comp hY_meas)
  have hmem_test : ∀ i : Fin m, testIdx i ∈ S_test := fun i ↦
    Finset.mem_image_of_mem testIdx (Finset.mem_univ i)
  have hmem_cal : ∀ j : Fin n, calIdx j ∈ S_cal := fun j ↦
    Finset.mem_image_of_mem calIdx (Finset.mem_univ j)
  let f_test : (S_test → 𝒴) → ℝ := fun v ↦
    ∑ i : Fin m, if v ⟨testIdx i, hmem_test i⟩ = k then (1 : ℝ) else 0
  let f_cal : (S_cal → 𝒴) → ℝ := fun v ↦
    (((∑ j : Fin n, if v ⟨calIdx j, hmem_cal j⟩ = k then (1 : ℕ) else 0) + 1 : ℕ) : ℝ)⁻¹
  have hf_test_meas : Measurable f_test := Finset.measurable_fun_sum _ fun i _ ↦
    Measurable.ite ((MeasurableSet.of_discrete (s := ({k} : Set 𝒴))).preimage
      (measurable_pi_apply (⟨testIdx i, hmem_test i⟩ : S_test))) measurable_const measurable_const
  have hf_cal_meas : Measurable f_cal :=
    (Measurable.of_discrete (f := fun r : ℕ ↦ ((r + 1 : ℕ) : ℝ)⁻¹)).comp
      (Finset.measurable_fun_sum _ fun j _ ↦ Measurable.ite
        ((MeasurableSet.of_discrete (s := ({k} : Set 𝒴))).preimage
          (measurable_pi_apply (⟨calIdx j, hmem_cal j⟩ : S_cal)))
        measurable_const measurable_const)
  have hcomp_test : (fun ω ↦ (Ntest ω : ℝ)) = f_test ∘ (fun ω (idx : S_test) ↦ Y ω idx.1) := by
    funext ω; simp only [Ntest, f_test, Function.comp_apply, Finset.card_filter, Nat.cast_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> simp
  have hcomp_cal :
      (fun ω ↦ ((Ncal ω + 1 : ℕ) : ℝ)⁻¹) = f_cal ∘ (fun ω (idx : S_cal) ↦ Y ω idx.1) := by
    funext ω; simp only [Ncal, f_cal, Function.comp_apply, Finset.card_filter]
  have hindep_rv : IndepFun (fun ω ↦ (Ntest ω : ℝ)) (fun ω ↦ ((Ncal ω + 1 : ℕ) : ℝ)⁻¹) μ := by
    rw [hcomp_test, hcomp_cal]; exact hindep_sets.comp hf_test_meas hf_cal_meas
  have hNtest_meas : Measurable fun ω ↦ (Ntest ω : ℝ) := by
    rw [hcomp_test]
    exact hf_test_meas.comp (Measurable.of_eval fun idx ↦ (measurable_pi_apply idx.1).comp hY_meas)
  have hNcal_meas : Measurable fun ω ↦ ((Ncal ω + 1 : ℕ) : ℝ)⁻¹ := by
    rw [hcomp_cal]
    exact hf_cal_meas.comp (Measurable.of_eval fun idx ↦ (measurable_pi_apply idx.1).comp hY_meas)
  have hfactor : ∫ ω, (Ntest ω : ℝ) / ((Ncal ω + 1 : ℕ) : ℝ) ∂μ =
      (∫ ω, (Ntest ω : ℝ) ∂μ) * (∫ ω, ((Ncal ω : ℝ) + 1)⁻¹ ∂μ) := by
    rw [show (fun ω ↦ (Ntest ω : ℝ) / ((Ncal ω + 1 : ℕ) : ℝ)) =
        fun ω ↦ (Ntest ω : ℝ) * ((Ncal ω + 1 : ℕ) : ℝ)⁻¹ from funext fun _ ↦ div_eq_mul_inv _ _,
      hindep_rv.integral_fun_mul_eq_mul_integral hNtest_meas.aestronglyMeasurable
        hNcal_meas.aestronglyMeasurable]
    congr 1; exact integral_congr_ae (ae_of_all μ fun _ ↦ by push_cast; rfl)
  let idx₀ : Fin (n + m) := ⟨0, by omega⟩
  let p_k : ℝ := μ.real {ω | Y ω idx₀ = k}
  have hprob_all : ∀ idx : Fin (n + m), μ.real {ω | Y ω idx = k} = p_k := fun idx ↦ by
    simp only [p_k, Measure.real]
    exact congrArg ENNReal.toReal ((hY_ident idx idx₀).measure_mem_eq
      (MeasurableSet.of_discrete (s := ({k} : Set 𝒴))))
  have htest_int : ∫ ω, (Ntest ω : ℝ) ∂μ = (m : ℝ) * p_k := by
    have hms_test : ∀ i : Fin m, MeasurableSet {ω | Y ω (testIdx i) = k} := fun i ↦
      (MeasurableSet.of_discrete (s := ({k} : Set 𝒴))).preimage
        ((measurable_pi_apply (testIdx i)).comp hY_meas)
    have hterm : ∀ i : Fin m,
        ∫ ω, {ω | Y ω (testIdx i) = k}.indicator (fun _ ↦ (1 : ℝ)) ω ∂μ = p_k := fun i ↦ by
      rw [integral_indicator (hms_test i), setIntegral_const, smul_eq_mul, mul_one,
        hprob_all (testIdx i)]
    rw [show (fun ω ↦ (Ntest ω : ℝ)) = fun ω ↦
        ∑ i : Fin m, {ω | Y ω (testIdx i) = k}.indicator (fun _ ↦ (1 : ℝ)) ω by
      ext ω; simp only [Ntest, Finset.card_filter, Nat.cast_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [Set.indicator_apply],
      integral_finsetSum Finset.univ fun i _ ↦ (integrable_const (1 : ℝ)).indicator (hms_test i)]
    simp_rw [hterm, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  change (((n + 1 : ℕ) : ℝ) / (m : ℝ)) * ∫ ω, (Ntest ω : ℝ) / ((Ncal ω + 1 : ℕ) : ℝ) ∂μ ≤ 1
  rw [hfactor, htest_int]
  rcases eq_or_lt_of_le (MeasureTheory.measureReal_nonneg (μ := μ) (s := {ω | Y ω idx₀ = k}))
    with hp0 | hp_pos
  · simp [show p_k = 0 from hp0.symm]
  · let pk : unitInterval := ⟨p_k, hp_pos.le, by simp [p_k]⟩
    have hinv_le : ∫ ω, ((Ncal ω : ℝ) + 1)⁻¹ ∂μ ≤ (((n : ℝ) + 1) * p_k)⁻¹ :=
      (hasLaw_card_filter_calIdx_binomial hY_meas hY_indep k pk
        (fun j ↦ hprob_all (calIdx j))).integral_inv_add_one_le hp_pos
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hp_ne : p_k ≠ 0 := hp_pos.ne'
    calc (((n + 1 : ℕ) : ℝ) / (m : ℝ)) * ((m : ℝ) * p_k * ∫ ω, ((Ncal ω : ℝ) + 1)⁻¹ ∂μ)
        ≤ (((n + 1 : ℕ) : ℝ) / (m : ℝ)) * ((m : ℝ) * p_k * (((n : ℝ) + 1) * p_k)⁻¹) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hinv_le (mul_nonneg hm_pos.le hp_pos.le)) (by positivity)
      _ = 1 := by push_cast; field_simp [hm_pos.ne', hn1_pos.ne', hp_ne]

/-- Finite-sample i.i.d. FCR control for `Adapt-InfoSP`: in the i.i.d. classification model on a
finite label space `𝒴`, with permutation-invariant score `S` having a.s. no ties, downward-closed
informative family `ℐ`, nonnegative weights `w` summing to `1`, and target level `α ∈ [0, 1)`,
`Adapt-InfoSP` controls the FCR at level `α`. -/
theorem adaptInfoSP_iid_fcr_le {n m : ℕ} (hm : 0 < m)
    {Ω 𝒳 𝒴 : Type*} [Fintype 𝒴]
    [MeasurableSpace Ω] [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [DiscreteMeasurableSpace 𝒴]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {S : (Fin (n + m) → 𝒳) → 𝒴 → 𝒳 → ℝ} (hS_inv : IsPermInvariantScore S)
    (hS_meas : ∀ y : 𝒴, Measurable fun p : (Fin (n + m) → 𝒳) × 𝒳 ↦ S p.1 y p.2)
    {X : Ω → Fin (n + m) → 𝒳} {Y : Ω → Fin (n + m) → 𝒴}
    (hX_meas : Measurable X) (hY_meas : Measurable Y)
    (h_indep : iIndepFun (fun k ω ↦ (X ω k, Y ω k)) μ)
    (h_ident : ∀ k l : Fin (n + m),
      IdentDistrib (fun ω ↦ (X ω k, Y ω k)) (fun ω ↦ (X ω l, Y ω l)) μ μ)
    (hinj : ∀ᵐ ω ∂μ, Function.Injective fun k : Fin (n + m) ↦ S (X ω) (Y ω k) (X ω k))
    (ℐ : Set (Set 𝒴)) (hdown : IsDownwardClosed ℐ)
    {w : 𝒴 → ℝ} (hw_nonneg : ∀ y, 0 ≤ w y) (hw_sum : ∑ y : 𝒴, w y = 1)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    selectiveFCR μ (fun ω ↦ adaptInfoSPProc ℐ S (X ω) (Y ω) w α) (fun ω i ↦ Y ω (testIdx i)) ≤
      α := by
  classical
  have h_exch := IsExchangeable.of_iIndepFun_of_identDistrib h_indep h_ident
  let E : (Fin (n + m) → 𝒴) → Set Ω := fun y ↦ {ω | Y ω = y}
  have hE_meas : ∀ y, MeasurableSet (E y) := measurableSet_eq_labelVec hY_meas
  let fy : (Fin (n + m) → 𝒴) → Ω → ℝ := fun y ω ↦
    selectiveFCP (adaptInfoSPProc ℐ S (X ω) y w α) (fun i ↦ y (testIdx i))
  have hf_decomp :
      (fun ω ↦ selectiveFCP (adaptInfoSPProc ℐ S (X ω) (Y ω) w α) (fun i ↦ Y ω (testIdx i))) =
      fun ω ↦ ∑ y : Fin (n + m) → 𝒴, (E y).indicator (fy y) ω := by
    ext ω; rw [Finset.sum_eq_single (Y ω)]
    · simp [E, fy]
    · intro y _ hy; simp [E, Ne.symm hy]
    · intro hnot; exact absurd (Finset.mem_univ (Y ω)) hnot
  let B : (Fin (n + m) → 𝒴) → ℝ := fun y ↦
    α * ∑ k : 𝒴, w k * (((n + 1 : ℕ) : ℝ) / (m : ℝ)) *
      ((#(Finset.univ.filter fun i : Fin m ↦ y (testIdx i) = k) : ℕ) : ℝ) /
      ((#(Finset.univ.filter fun j : Fin n ↦ y (calIdx j) = k) + 1 : ℕ) : ℝ)
  have hslice_le : ∀ y : Fin (n + m) → 𝒴, ∫ ω in E y, fy y ω ∂μ ≤ μ.real (E y) * B y := by
    intro y
    by_cases hμ0 : μ (E y) = 0
    · rw [setIntegral_measure_zero (fy y) hμ0]; simp [Measure.real, hμ0]
    · have hprob_y := ProbabilityTheory.cond_isProbabilityMeasure hμ0
      have h_inj_y : ∀ᵐ ω ∂(μ[|E y]),
          Function.Injective fun k : Fin (n + m) ↦ S (X ω) (y k) (X ω k) := by
        filter_upwards [ProbabilityTheory.cond_absolutelyContinuous (μ := μ) (s := E y) hinj,
          ProbabilityTheory.ae_cond_mem (μ := μ) (hE_meas y)] with ω hω hYeq
        have hYeq' : Y ω = y := hYeq
        simpa only [hYeq'] using hω
      have hbound_y : ∫ ω, fy y ω ∂(μ[|E y]) ≤ B y :=
        adaptInfoSP_classCond_fcr_le hm hS_inv hS_meas hX_meas y
          (isClassExchangeable_cond_of_isExchangeable hX_meas hY_meas h_exch y)
          h_inj_y ℐ hdown hw_nonneg hα0 hα1
      have hμ_real_pos : 0 < μ.real (E y) := ENNReal.toReal_pos hμ0 (measure_ne_top μ (E y))
      have hcond_int : ∫ ω, fy y ω ∂(μ[|E y]) = (μ.real (E y))⁻¹ * ∫ ω in E y, fy y ω ∂μ := by
        simp only [ProbabilityTheory.cond, integral_smul_measure, smul_eq_mul, Measure.real,
          ENNReal.toReal_inv]
      rw [show ∫ ω in E y, fy y ω ∂μ = μ.real (E y) * ∫ ω, fy y ω ∂(μ[|E y]) by
        rw [hcond_int, mul_inv_cancel_left₀ hμ_real_pos.ne']]
      exact mul_le_mul_of_nonneg_left hbound_y hμ_real_pos.le
  have hsum_ratio_eq : ∀ k : 𝒴,
      ∑ y : Fin (n + m) → 𝒴, μ.real (E y) *
        (((#(Finset.univ.filter fun i : Fin m ↦ y (testIdx i) = k) : ℕ) : ℝ) /
         ((#(Finset.univ.filter fun j : Fin n ↦ y (calIdx j) = k) + 1 : ℕ) : ℝ)) =
      ∫ ω, ((#(Finset.univ.filter fun i : Fin m ↦ Y ω (testIdx i) = k) : ℕ) : ℝ) /
        ((#(Finset.univ.filter fun j : Fin n ↦ Y ω (calIdx j) = k) + 1 : ℕ) : ℝ) ∂μ := by
    intro k
    let rfun : (Fin (n + m) → 𝒴) → ℝ := fun y ↦
      ((#(Finset.univ.filter fun i : Fin m ↦ y (testIdx i) = k) : ℕ) : ℝ) /
      ((#(Finset.univ.filter fun j : Fin n ↦ y (calIdx j) = k) + 1 : ℕ) : ℝ)
    change ∑ y : Fin (n + m) → 𝒴, μ.real (E y) * rfun y = ∫ ω, rfun (Y ω) ∂μ
    have hr_decomp : (fun ω ↦ rfun (Y ω)) =
        fun ω ↦ ∑ y : Fin (n + m) → 𝒴, (E y).indicator (fun _ ↦ rfun y) ω := by
      ext ω; rw [Finset.sum_eq_single (Y ω)]
      · simp [E]
      · intro y _ hy; simp [E, Ne.symm hy]
      · intro hnot; exact absurd (Finset.mem_univ (Y ω)) hnot
    rw [hr_decomp, integral_finsetSum Finset.univ fun y _ ↦
      (integrable_const (rfun y)).indicator (hE_meas y)]
    exact Finset.sum_congr rfl fun y _ ↦ by
      rw [integral_indicator (hE_meas y), setIntegral_const, smul_eq_mul]
  rw [selectiveFCR_def]
  calc ∫ ω, selectiveFCP (adaptInfoSPProc ℐ S (X ω) (Y ω) w α) (fun i ↦ Y ω (testIdx i)) ∂μ
      = ∑ y : Fin (n + m) → 𝒴, ∫ ω in E y, fy y ω ∂μ := by
        rw [hf_decomp, integral_finsetSum Finset.univ fun y _ ↦
          (integrable_selectiveFCP_adaptInfoSPProc S hS_meas X hX_meas y ℐ hdown w α).indicator
            (hE_meas y)]
        exact Finset.sum_congr rfl fun y _ ↦ integral_indicator (hE_meas y)
    _ ≤ ∑ y : Fin (n + m) → 𝒴, μ.real (E y) * B y := Finset.sum_le_sum fun y _ ↦ hslice_le y
    _ = α * ∑ k : 𝒴, w k * ((((n + 1 : ℕ) : ℝ) / (m : ℝ)) *
          ∑ y : Fin (n + m) → 𝒴, μ.real (E y) *
            (((#(Finset.univ.filter fun i : Fin m ↦ y (testIdx i) = k) : ℕ) : ℝ) /
             ((#(Finset.univ.filter fun j : Fin n ↦ y (calIdx j) = k) + 1 : ℕ) : ℝ))) := by
        simp_rw [B, Finset.mul_sum]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun y _ ↦ by ring
    _ = α * ∑ k : 𝒴, w k * ((((n + 1 : ℕ) : ℝ) / (m : ℝ)) *
          ∫ ω, ((#(Finset.univ.filter fun i : Fin m ↦ Y ω (testIdx i) = k) : ℕ) : ℝ) /
            ((#(Finset.univ.filter fun j : Fin n ↦ Y ω (calIdx j) = k) + 1 : ℕ) : ℝ) ∂μ) := by
        simp_rw [hsum_ratio_eq]
    _ ≤ α * ∑ k : 𝒴, w k * 1 := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦
        mul_le_mul_of_nonneg_left (iid_ratio_integral_le hm hY_meas
          (h_indep.comp (fun _ ↦ Prod.snd) (fun _ ↦ measurable_snd))
          (fun a b ↦ (h_ident a b).comp measurable_snd) k) (hw_nonneg k)) hα0
    _ = α := by simp [hw_sum]

/-- Post-processed classification variant of `adaptInfoSP_iid_fcr_le`: replacing empty prediction
sets via `postProcessClassif` preserves i.i.d. FCR control at level `α`. -/
theorem adaptInfoSP_postProcessClassif_iid_fcr_le {n m : ℕ} (hm : 0 < m)
    {Ω 𝒳 𝒴 : Type*} [Fintype 𝒴]
    [MeasurableSpace Ω] [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [DiscreteMeasurableSpace 𝒴]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {S : (Fin (n + m) → 𝒳) → 𝒴 → 𝒳 → ℝ} (hS_inv : IsPermInvariantScore S)
    (hS_meas : ∀ y : 𝒴, Measurable fun p : (Fin (n + m) → 𝒳) × 𝒳 ↦ S p.1 y p.2)
    {X : Ω → Fin (n + m) → 𝒳} {Y : Ω → Fin (n + m) → 𝒴}
    (hX_meas : Measurable X) (hY_meas : Measurable Y)
    (h_indep : iIndepFun (fun k ω ↦ (X ω k, Y ω k)) μ)
    (h_ident : ∀ k l : Fin (n + m),
      IdentDistrib (fun ω ↦ (X ω k, Y ω k)) (fun ω ↦ (X ω l, Y ω l)) μ μ)
    (hinj : ∀ᵐ ω ∂μ, Function.Injective fun k : Fin (n + m) ↦ S (X ω) (Y ω k) (X ω k))
    (ℐ : Set (Set 𝒴)) (hdown : IsDownwardClosed ℐ)
    {w : 𝒴 → ℝ} (hw_nonneg : ∀ y, 0 ≤ w y) (hw_sum : ∑ y : 𝒴, w y = 1)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (y₀ : Ω → Fin m → 𝒴) (hy₀_meas : ∀ i, Measurable fun ω ↦ y₀ ω i) :
    selectiveFCR μ
      (fun ω ↦ postProcessClassif (y₀ ω) (adaptInfoSPProc ℐ S (X ω) (Y ω) w α))
      (fun ω i ↦ Y ω (testIdx i)) ≤ α := by
  have hint_post := integrable_of_discrete_labelVec (μ := μ) hY_meas
    (fun y ω ↦ selectiveFCP (postProcessClassif (y₀ ω) (adaptInfoSPProc ℐ S (X ω) y w α))
      (fun i ↦ y (testIdx i)))
    fun y ↦ Integrable.of_bound
      (measurable_selectiveFCP_postProcess_adaptInfoSPProc S hS_meas X hX_meas y ℐ hdown w α
        y₀ hy₀_meas).aestronglyMeasurable 1 (ae_of_all μ fun ω ↦ by
      rw [Real.norm_of_nonneg (selectiveFCP_nonneg _ _)]; exact selectiveFCP_le_one _ _)
  have hint_raw := integrable_of_discrete_labelVec (μ := μ) hY_meas
    (fun y ω ↦ selectiveFCP (adaptInfoSPProc ℐ S (X ω) y w α) (fun i ↦ y (testIdx i)))
    fun y ↦ integrable_selectiveFCP_adaptInfoSPProc (μ := μ) S hS_meas X hX_meas y ℐ hdown w α
  have hmono := integral_mono hint_post hint_raw fun ω ↦
    selectiveFCP_postProcessClassif_le (y₀ ω) _ _
  exact hmono.trans (adaptInfoSP_iid_fcr_le hm hS_inv hS_meas hX_meas hY_meas h_indep h_ident hinj
    ℐ hdown hw_nonneg hw_sum hα0 hα1)

end IIDFCR

/-! ### 4. Concrete `[Nontrivial]` non-vacuity witness -/

section Witness

/-- Concrete nontrivial witness on `Fin 2` labels with continuous covariates on `[0, 1]`,
unequal weights `w = ![1 / 3, 2 / 3]` summing to `1`, `n = 1`, `m = 2`, and `α = 1 / 2`, jointly
verifying `adaptInfoSP_classCond_fcr_le` (with explicit upper bound `5 / 12`) and
`adaptInfoSP_iid_fcr_le` (with upper bound `1 / 2`). -/
theorem adapt_infoSP_nonvacuous :
    let ℐ : Set (Set (Fin 2)) := {C | (0 : Fin 2) ∉ C}
    let S : (Fin (1 + 2) → ℝ) → Fin 2 → ℝ → ℝ := fun _ y x ↦ if y = 0 then x else x + 2
    let w : Fin 2 → ℝ := ![1 / 3, 2 / 3]
    let Y_det : Fin (1 + 2) → Fin 2 := ![0, 0, 1]
    let μ_cc : Measure (Fin (1 + 2) → ℝ) := unitCubeMeasure (Fin (1 + 2))
    let ν_Y : Measure (Fin 2) :=
      ((1 / 2 : ℝ≥0) : ℝ≥0∞) • Measure.dirac 0 + ((1 / 2 : ℝ≥0) : ℝ≥0∞) • Measure.dirac 1
    let μ_iid : Measure (Fin (1 + 2) → ℝ × Fin 2) :=
      Measure.pi fun _ : Fin (1 + 2) ↦ (volume.restrict (Set.Icc (0 : ℝ) 1)).prod ν_Y
    Nontrivial (Fin 2) ∧ w 0 ≠ w 1 ∧ (∑ y : Fin 2, w y = 1) ∧
      IsProbabilityMeasure μ_cc ∧ IsProbabilityMeasure μ_iid ∧
      selectiveFCR μ_cc (fun ω ↦ adaptInfoSPProc ℐ S ω Y_det w (1 / 2))
        (fun _ i ↦ Y_det (testIdx i)) ≤ 5 / 12 ∧
      selectiveFCR μ_iid
        (fun ω ↦ adaptInfoSPProc ℐ S (fun k ↦ (ω k).1) (fun k ↦ (ω k).2) w (1 / 2))
        (fun ω i ↦ (ω (testIdx i)).2) ≤ 1 / 2 := by
  intro ℐ S w Y_det μ_cc ν_Y μ_iid
  have hw_nonneg : ∀ y : Fin 2, 0 ≤ w y := fun y ↦ by fin_cases y <;> norm_num [w]
  have hw_sum : ∑ y : Fin 2, w y = 1 := by simp [Fin.sum_univ_two, w]; norm_num
  have hw_ne : w 0 ≠ w 1 := by simp [w]; norm_num
  have hdown : IsDownwardClosed ℐ := fun _ _ hsub hC h0 ↦ hC (hsub h0)
  have hS_inv : IsPermInvariantScore S := isPermInvariantScore_const _
  have hS_meas : ∀ y : Fin 2, Measurable fun p : (Fin (1 + 2) → ℝ) × ℝ ↦ S p.1 y p.2 := fun y ↦ by
    fin_cases y
    · simpa [S] using measurable_snd
    · simpa [S] using measurable_snd.add_const (2 : ℝ)
  have hvol_prob : IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    ⟨by simp [Real.volume_Icc]⟩
  have hνY_prob : IsProbabilityMeasure ν_Y := ⟨by
    simp only [ν_Y, add_apply, smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
    exact_mod_cast (by norm_num : ((1 / 2 : ℝ≥0) + (1 / 2 : ℝ≥0) : ℝ≥0) = 1)⟩
  have hprod_prob : IsProbabilityMeasure ((volume.restrict (Set.Icc (0 : ℝ) 1)).prod ν_Y) :=
    Measure.prod.instIsProbabilityMeasure _ _
  have hμ_cc_prob : IsProbabilityMeasure μ_cc := inferInstance
  have hμ_iid_prob : IsProbabilityMeasure μ_iid := Measure.pi.instIsProbabilityMeasure _
  have hcc_Icc : ∀ᵐ ω ∂μ_cc, ∀ k : Fin (1 + 2), ω k ∈ Set.Icc (0 : ℝ) 1 := by
    have hcompl : μ_cc (Set.univ.pi fun _ : Fin (1 + 2) ↦ Set.Icc (0 : ℝ) 1)ᶜ = 0 := by
      rw [prob_compl_eq_zero_iff (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc)]
      simpa [μ_cc, Real.volume_Icc] using
        unitCubeMeasure_univ_pi (Fin (1 + 2)) (fun _ ↦ Set.Icc 0 1)
    rw [ae_iff]
    exact measure_mono_null (fun _ hω ↦ by
      simpa only [Set.mem_compl_iff, Set.mem_univ_pi, Set.mem_ofPred_eq] using hω) hcompl
  have hcc_inj_id : ∀ᵐ ω ∂μ_cc, Function.Injective ω :=
    ae_injective_of_map_absolutelyContinuous measurable_id.aemeasurable
      (by simpa [μ_cc] using unitCubeMeasure_absolutelyContinuous_volume (Fin (1 + 2)))
  have hinj_of_Icc : ∀ (x : Fin (1 + 2) → ℝ) (y : Fin (1 + 2) → Fin 2),
      Function.Injective x → (∀ k, x k ∈ Set.Icc (0 : ℝ) 1) →
      Function.Injective fun k ↦ S x (y k) (x k) := fun x y hx hIcc k₁ k₂ heq ↦ hx <| by
    have h1 := hIcc k₁; have h2 := hIcc k₂; simp only [S] at heq
    split_ifs at heq <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have hcc_bound :
      selectiveFCR μ_cc (fun ω ↦ adaptInfoSPProc ℐ S ω Y_det w (1 / 2))
        (fun _ i ↦ Y_det (testIdx i)) ≤ 5 / 12 := by
    refine (adaptInfoSP_classCond_fcr_le (n := 1) (m := 2) (by omega)
      hS_inv hS_meas measurable_id Y_det
      (fun σ _ ↦ isExchangeable_id_unitCubeMeasure (Fin (1 + 2)) σ)
      (by filter_upwards [hcc_inj_id, hcc_Icc] with ω h1 h2; exact hinj_of_Icc ω Y_det h1 h2)
      ℐ hdown hw_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)).trans_eq ?_
    rw [Fin.sum_univ_two,
      show #(Finset.univ.filter fun i : Fin 2 ↦ Y_det (testIdx i) = 0) = 1 by decide,
      show #(Finset.univ.filter fun i : Fin 2 ↦ Y_det (testIdx i) = 1) = 1 by decide,
      show #(Finset.univ.filter fun j : Fin 1 ↦ Y_det (calIdx j) = 0) = 1 by decide,
      show #(Finset.univ.filter fun j : Fin 1 ↦ Y_det (calIdx j) = 1) = 0 by decide]
    simp [w]; norm_num
  have hX_meas : Measurable (fun (ω : Fin (1 + 2) → ℝ × Fin 2) k ↦ (ω k).1) :=
    Measurable.of_eval fun k ↦ measurable_fst.comp (measurable_pi_apply k)
  have hY_meas : Measurable (fun (ω : Fin (1 + 2) → ℝ × Fin 2) k ↦ (ω k).2) :=
    Measurable.of_eval fun k ↦ measurable_snd.comp (measurable_pi_apply k)
  have hmap_X : Measure.map (fun (ω : Fin (1 + 2) → ℝ × Fin 2) k ↦ (ω k).1) μ_iid = μ_cc := by
    have hfst : Measure.map Prod.fst ((volume.restrict (Set.Icc (0 : ℝ) 1)).prod ν_Y) =
        volume.restrict (Set.Icc (0 : ℝ) 1) := by rw [Measure.map_fst_prod, measure_univ, one_smul]
    simpa [μ_iid, μ_cc, unitCubeMeasure_def, hfst] using Measure.pi_map_pi
      (μ := fun _ : Fin (1 + 2) ↦ (volume.restrict (Set.Icc (0 : ℝ) 1)).prod ν_Y)
      (f := fun _ ↦ Prod.fst) (fun _ ↦ measurable_fst.aemeasurable)
  have hiid_inj_X : ∀ᵐ ω ∂μ_iid, Function.Injective (fun k : Fin (1 + 2) ↦ (ω k).1) :=
    ae_injective_of_map_absolutelyContinuous hX_meas.aemeasurable
      (hmap_X.symm ▸ unitCubeMeasure_absolutelyContinuous_volume (Fin (1 + 2)))
  have hiid_Icc : ∀ᵐ ω ∂μ_iid, ∀ k : Fin (1 + 2), (ω k).1 ∈ Set.Icc (0 : ℝ) 1 :=
    (ae_map_iff hX_meas.aemeasurable (by
      rw [show {x : Fin (1 + 2) → ℝ | ∀ k : Fin (1 + 2), x k ∈ Set.Icc (0 : ℝ) 1} =
          Set.univ.pi fun _ : Fin (1 + 2) ↦ Set.Icc (0 : ℝ) 1 by
        ext x; simp only [Set.mem_ofPred_eq, Set.mem_univ_pi]]
      exact MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc)).mp (hmap_X.symm ▸ hcc_Icc)
  have hiid_bound :
      selectiveFCR μ_iid
        (fun ω ↦ adaptInfoSPProc ℐ S (fun k ↦ (ω k).1) (fun k ↦ (ω k).2) w (1 / 2))
        (fun ω i ↦ (ω (testIdx i)).2) ≤ 1 / 2 :=
    adaptInfoSP_iid_fcr_le (n := 1) (m := 2) (by omega) hS_inv hS_meas hX_meas hY_meas
      (iIndepFun_pi fun _ ↦ measurable_id.aemeasurable)
      (fun k l ↦ ⟨(measurable_pi_apply k).aemeasurable, (measurable_pi_apply l).aemeasurable, by
        rw [(measurePreserving_eval _ k).map_eq, (measurePreserving_eval _ l).map_eq]⟩)
      (by filter_upwards [hiid_inj_X, hiid_Icc] with ω h1 h2
          exact hinj_of_Icc (fun k ↦ (ω k).1) (fun k ↦ (ω k).2) h1 h2)
      ℐ hdown hw_nonneg hw_sum (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
  exact ⟨inferInstance, hw_ne, hw_sum, hμ_cc_prob, hμ_iid_prob, hcc_bound, hiid_bound⟩

end Witness

end Papers.arxiv_2403_12295
